#lang pyret

provide *
provide-types *
import ast as A
import sets as S
import file("ast-anf.arr") as N
import file("js-ast.arr") as J
import file("gensym.arr") as G
import file("compile-structs.arr") as CS
import file("concat-lists.arr") as CL
import string-dict as D
import srcloc as SL

type ConcatList = CL.ConcatList
type NameSet = D.MutableStringDict<A.Name>

cl-sing = CL.concat-singleton
cl-empty = CL.concat-empty
cl-snoc = CL.concat-snoc
cl-cons = CL.concat-cons
ns-empty = D.make-mutable-string-dict

# !mutates s1
fun remove-overlap-now(s1 :: NameSet, s2 :: NameSet) -> Nothing:
  for D.each-key-now(k2 from s2):
    s1.remove-now(k2)
  end
end

data GraphNode:
  | node(successors :: List<String>,
      decl-vars :: NameSet,
      used-vars :: NameSet,
      ref live-vars :: Option<NameSet>,
      ref dead-vars :: List<String>)
end

data CaseResults:
  | c-exp(exp :: J.JExpr, other-stmts :: ConcatList<J.JStmt>)
  | c-field(field :: J.JField, other-stmts :: ConcatList<J.JStmt>)
  | c-block(block :: J.JBlock, new-cases :: ConcatList<J.JCase>)
end

data RegisterAllocation:
  | results(body :: ConcatList<J.JCase>, kept-vars :: NameSet)
end

fun-vars :: D.MutableStringDict<{NameSet; NameSet}> = D.make-mutable-string-dict()

fun used-vars-jblock(b :: J.JBlock, so-far :: NameSet, decls :: NameSet) -> NameSet block:
  cases(J.JBlock) b block:
    | j-block1(s) => used-vars-jstmt(s, so-far, decls)
    | j-block(stmts) =>
      for CL.each(s from stmts):
        used-vars-jstmt(s, so-far, decls)
      end
      so-far
  end
end
fun used-vars-jstmt(s :: J.JStmt, so-far :: NameSet, decls :: NameSet) -> NameSet:
  cases(J.JStmt) s block:
    | j-var(name, rhs) =>
      shadow so-far = used-vars-jexpr(rhs, so-far)
      k = name.key()
      so-far.remove-now(k)
      decls.set-now(k, name)
      so-far
    | j-if1(cond, consq) =>
      shadow so-far = used-vars-jexpr(cond, so-far)
      used-vars-jblock(consq, so-far, decls)
    | j-if(cond, consq, alt) =>
      shadow so-far = used-vars-jexpr(cond, so-far)
      shadow so-far = used-vars-jblock(consq, so-far, decls)
      used-vars-jblock(alt, so-far, decls)
    | j-return(expr) =>
      used-vars-jexpr(expr, so-far)
    | j-try-catch(body, exn, catch) =>
      shadow so-far = used-vars-jblock(catch, so-far, decls)
      so-far.remove-now(exn.key())
      used-vars-jblock(body, so-far, decls)
    | j-throw(exp) => used-vars-jexpr(exp, so-far)
    | j-expr(expr) => used-vars-jexpr(expr, so-far)
    | j-break => so-far
    | j-continue => so-far
    | j-switch(exp, branches) =>
      shadow so-far = used-vars-jexpr(exp, so-far)
      for CL.each(b from branches):
        used-vars-jcase(b, so-far, decls)
      end
      so-far
    | j-while(cond, body) =>
      shadow so-far = used-vars-jexpr(cond, so-far)
      used-vars-jblock(body, so-far, decls)
    | j-for(create-var, init, cont, update, body) =>
      shadow so-far = used-vars-jexpr(init, so-far)
      shadow so-far = used-vars-jexpr(update, so-far)
      shadow so-far = used-vars-jblock(body, so-far, decls)
      when create-var and J.is-j-assign(init) block:
        k = init.name.key()
        so-far.remove-now(k)
        decls.set-now(k, init.name)
      end
      so-far
  end
end
fun used-vars-jexpr(e :: J.JExpr, so-far :: NameSet) -> NameSet:
  cases(J.JExpr) e block:
    | j-sourcenode(_, _, expr) => used-vars-jexpr(expr, so-far)
    | j-parens(exp) => used-vars-jexpr(exp, so-far)
    | j-unop(exp, op) => used-vars-jexpr(exp, so-far)
    | j-binop(left, op, right) =>
      shadow so-far = used-vars-jexpr(left, so-far)
      used-vars-jexpr(right, so-far)
    | j-fun(id, _, args, body) =>
      {declared; used} =
        if fun-vars.has-key-now(id) block:
          fun-vars.get-value-now(id)
        else:
          d = ns-empty()
          vars = {d; used-vars-jblock(body, ns-empty(), d)}
          fun-vars.set-now(id, vars)
          vars
        end
      so-far.merge-now(used)
      remove-overlap-now(so-far, declared)
      for CL.each(a from args):
        so-far.remove-now(a.key())
      end
      so-far
    | j-new(func, args) =>
      shadow so-far = used-vars-jexpr(func, so-far)
      for CL.each(a from args):
        used-vars-jexpr(a, so-far)
      end
      so-far
    | j-app(func, args) =>
      shadow so-far = used-vars-jexpr(func, so-far)
      for CL.each(a from args):
        used-vars-jexpr(a, so-far)
      end
      so-far
    | j-method(obj, meth, args) =>
      shadow so-far = used-vars-jexpr(obj, so-far)
      for CL.each(a from args):
        used-vars-jexpr(a, so-far)
      end
      so-far
    | j-ternary(test, consq, altern) =>
      shadow so-far = used-vars-jexpr(test, so-far)
      shadow so-far = used-vars-jexpr(consq, so-far)
      used-vars-jexpr(altern, so-far)
    | j-assign(name, rhs) =>
      shadow so-far = used-vars-jexpr(rhs, so-far)
      so-far.set-now(name.key(), name)
      so-far
    | j-bracket-assign(obj, field, rhs) =>
      shadow so-far = used-vars-jexpr(obj, so-far)
      shadow so-far = used-vars-jexpr(field, so-far)
      used-vars-jexpr(rhs, so-far)
    | j-dot-assign(obj, name, rhs) =>
      shadow so-far = used-vars-jexpr(obj, so-far)
      used-vars-jexpr(rhs, so-far)
    | j-dot(obj, field) => used-vars-jexpr(obj, so-far)
    | j-bracket(obj, field) =>
      shadow so-far = used-vars-jexpr(obj, so-far)
      used-vars-jexpr(field, so-far)
    | j-list(_, elts) =>
      for CL.each(elt from elts):
        used-vars-jexpr(elt, so-far)
      end
      so-far
    | j-obj(fields) =>
      for CL.each(f from fields):
        used-vars-jfield(f, so-far)
      end
      so-far
    | j-id(id) =>
      so-far.set-now(id.key(), id)
      so-far
    | j-str(_) => so-far
    | j-num(_) => so-far
    | j-true => so-far
    | j-false => so-far
    | j-null => so-far
    | j-undefined => so-far
    | j-label(_) => so-far
    | j-raw-code(_) => so-far
  end
end
fun used-vars-jcase(c :: J.JCase, so-far :: NameSet, decls :: NameSet) -> NameSet:
  cases(J.JCase) c block:
    | j-case(exp, body) =>
      shadow so-far = used-vars-jexpr(exp, so-far)
      used-vars-jblock(body, so-far, decls)
    | j-default(body) => used-vars-jblock(body, so-far, decls)
  end
end
fun used-vars-jfield(f :: J.JField, so-far :: NameSet) -> NameSet:
  used-vars-jexpr(f.value, so-far)
end

fun compute-live-vars(n :: GraphNode, dag :: D.MutableStringDict<GraphNode>, discardable :: NameSet) -> NameSet:
  cases(Option) n!live-vars block:
    | some(live) =>
      live
    | none =>
      live = ns-empty()
      for each(follow-key from n.successors):
        # Note: this is false only for the exit block of the function
        # which isn't currently present in the DAG (todo: why not?)
        when dag.has-key-now(follow-key):
          live.merge-now(compute-live-vars(dag.get-value-now(follow-key), dag, discardable))
        end
      end
      dead = for D.fold-keys-now(acc from empty, k from n.decl-vars):
        if live.has-key-now(k) block: acc
        else:
          discardable.set-now(k, n.decl-vars.get-value-now(k))
          if n.used-vars.has-key-now(k): acc else: link(k, acc) end
        end
      end
      live.merge-now(n.used-vars)
      remove-overlap-now(live, n.decl-vars)
      n!{live-vars: some(live), dead-vars: dead}
      live
  end
end

fun stmts-of(blk :: J.JBlock):
  cases(J.JBlock) blk:
    | j-block1(s) => cl-sing(s)
    | j-block(stmts) => stmts
  end
end

fun find-steps-to(stmts :: ConcatList<J.JStmt>, step-key :: String, acc :: List<String>, cases-dispatches :: ConcatList<J.JStmt>) -> List<String>:
  for CL.foldr(shadow acc from acc, stmt from stmts):
    cases(J.JStmt) stmt:
      | j-var(name, rhs) => acc
      | j-if1(cond, consq) => find-steps-to(stmts-of(consq), step-key, acc, cases-dispatches)
      | j-if(cond, consq, alt) =>
        acc
          ^ find-steps-to(stmts-of(consq), step-key, _, cases-dispatches)
          ^ find-steps-to(stmts-of(alt), step-key, _, cases-dispatches)
      | j-return(expr) => acc
      | j-try-catch(body, exn, catch) => acc # ignoring for now, because we know we don't use these
      | j-throw(exp) => acc
      | j-expr(expr) =>
        if J.is-j-assign(expr) and (expr.name.key() == step-key):
          if J.is-j-label(expr.rhs):
            # simple assignment statement to $step
            link(tostring(expr.rhs.label.get()), acc)
          else if J.is-j-binop(expr.rhs) and (expr.rhs.op == J.j-or):
            # $step gets a cases dispatch
            # ASSUMES that the dispatch table is assigned before toplevel is defined.
            # (see cases-dispatches in anf-loop-compiler.arr)
            now-looking = cases-dispatches.find({(elt :: J.JStmt): elt.name == expr.rhs.left.obj.id}).value.rhs
            for CL.foldl(shadow acc from link(tostring(expr.rhs.right.label.get()), acc), field from now-looking.fields):
              link(tostring(field.value.label.get()), acc)
            end
          else if J.is-j-num(expr.rhs):
            acc
          else if J.is-j-ternary(expr.rhs):
            # ASSUMES that the only current use of $step = ( ? : )
            # comes from compile-split-if
            link(tostring(expr.rhs.consq.label.get()), link(tostring(expr.rhs.altern.label.get()), acc))
          else:
            raise({err: "Should not happen", expr: expr})
          end
        else:
          acc
        end
      | j-break => acc
      | j-continue => acc
      | j-switch(exp, branches) => acc
      | j-while(cond, body) => acc
      | j-for(create-var, init, cont, update, body) => acc
    end
  end
end


fun ignorable(rhs):
  cases(J.JExpr) rhs:
    | j-sourcenode(_, _, e) => ignorable(e)
    | j-parens(e) => ignorable(e)
    | j-ternary(test, consq, alt) => ignorable(test) and ignorable(consq) and ignorable(alt)
    | j-dot(obj, field) => ignorable(obj)
    | j-bracket(obj, field) => ignorable(obj) and ignorable(field)
    | j-list(_, elts) => elts.all(ignorable)
    | j-obj(fields) => fields.all(lam(f): ignorable(f.value) end)
    | j-id(_) => true
    | j-str(_) => true
    | j-num(_) => true
    | j-true => true
    | j-false => true
    | j-undefined => true
    | j-null => true
    | else => false
  end
end



fun elim-dead-vars-jblock(b :: J.JBlock, dead-vars :: List<String>):
  cases(J.JBlock) b:
    | j-block1(s) =>
      if is-pointless-j-var(s, dead-vars): J.j-block(cl-empty)
      else: b
      end
    | j-block(stmts) => J.j-block(elim-dead-vars-jstmts(stmts, dead-vars))
  end
end

fun is-pointless-j-var(s, dead-vars):
  cases(J.JStmt) s:
    | j-var(name, rhs) => dead-vars.member(name.key()) and ignorable(rhs)
    | else => false
  end
end

fun elim-dead-vars-jstmts(stmts :: ConcatList<J.JStmt>, dead-vars :: List<String>):
  for CL.foldl(acc from cl-empty, s from stmts):
    cases(J.JStmt) s:
      | j-var(name, rhs) =>
        if dead-vars.member(name.key()):
          if ignorable(rhs): acc
          else: acc ^ cl-snoc(_, J.j-expr(rhs))
          end
        else: acc ^ cl-snoc(_, s)
        end
      | j-if1(cond, consq) =>
        acc ^ cl-snoc(_, J.j-if1(cond, elim-dead-vars-jblock(consq, dead-vars)))
      | j-if(cond, consq, alt) =>
        acc ^ cl-snoc(_,
          J.j-if(cond, elim-dead-vars-jblock(consq, dead-vars), elim-dead-vars-jblock(alt, dead-vars)))
      | j-return(expr) => acc ^ cl-snoc(_, s)
      | j-try-catch(body, exn, catch) =>
        acc ^ cl-snoc(_,
          J.j-try-catch(elim-dead-vars-jblock(body, dead-vars), exn, elim-dead-vars-jblock(catch, dead-vars)))
      | j-throw(exp) => acc ^ cl-snoc(_, s)
      | j-expr(expr) => acc ^ cl-snoc(_, s)
      | j-break => acc ^ cl-snoc(_, s)
      | j-continue => acc ^ cl-snoc(_, s)
      | j-switch(exp, branches) =>
        new-switch-branches = for map(b from branches):
          elim-dead-vars-jcase(b, dead-vars)
        end
        acc ^ cl-snoc(_, J.j-switch(exp, new-switch-branches))
      | j-while(cond, body) =>
        acc ^ cl-snoc(_, J.j-while(cond, elim-dead-vars-jblock(body, dead-vars)))
      | j-for(create-var, init, cont, update, body) =>
        acc ^ cl-snoc(_, J.j-for(create-var, init, cont, update, elim-dead-vars-jblock(body, dead-vars)))
    end
  end
end
fun elim-dead-vars-jcase(c :: J.JCase, dead-vars :: List<String>):
  cases(J.JCase) c:
    | j-default(body) => J.j-default(elim-dead-vars-jblock(body, dead-vars))
    | j-case(exp, body) => J.j-case(exp, elim-dead-vars-jblock(body, dead-vars))
  end
end

fun simplify(body-cases :: ConcatList<J.JCase>, step :: A.Name, cases-dispatches :: ConcatList<J.JStmt>) -> RegisterAllocation block:
  step-key = step.key()
  dag = D.make-mutable-string-dict()
  for CL.each(body-case from body-cases):
    when J.is-j-case(body-case) block:
      label = tostring(body-case.exp.label.get())
      steps = find-steps-to(stmts-of(body-case.body), step-key, empty, cases-dispatches)
      decls = ns-empty()
      used = used-vars-jcase(body-case, ns-empty(), decls)
      dag.set-now(label, node(steps, decls, used, none, empty))
    end
  end
  discardable-vars = ns-empty()
  kept-vars = ns-empty()
  for D.each-key-now(lbl from dag) block:
    n = dag.get-value-now(lbl)
    compute-live-vars(n, dag, discardable-vars)
    kept-vars.merge-now(n.decl-vars)
  end
  remove-overlap-now(kept-vars, discardable-vars)

  dead-assignment-eliminated = for CL.map(body-case from body-cases):
    dead = dag.get-value-now(tostring(body-case.exp.label.get()))!dead-vars
    if is-empty(dead): body-case
    else: elim-dead-vars-jcase(body-case, dead)
    end
  end
  results(dead-assignment-eliminated, kept-vars)
end
