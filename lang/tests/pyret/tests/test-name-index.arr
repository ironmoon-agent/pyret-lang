import ast as A
import srcloc as S
import lists as L
import file("../../../src/arr/compiler/name-index.arr") as NI
import file("../../../src/arr/compiler/compile-lib.arr") as CL
import file("../../../src/arr/compiler/compile-structs.arr") as CS
import file("../../../src/arr/compiler/cli-module-loader.arr") as CLI
import file("../test-compile-helper.arr") as C

# fun foo(x): print(x) end
# foo(1)
fun at(line, start-col, start-char, end-col, end-char):
  S.srcloc("t", line, start-col, start-char, line, end-col, end-char)
end
foo = A.s-atom("foo", 1)
x = A.s-atom("x", 2)
print-global = A.s-global("print")
foo-bind = at(1, 4, 4, 7, 7)
x-bind = at(1, 8, 8, 9, 9)
print-use = at(1, 12, 12, 17, 17)
x-use = at(1, 18, 18, 19, 19)
foo-use = at(2, 0, 25, 3, 28)
sites = [list:
  NI.binding-site(foo-bind, foo),
  NI.binding-site(x-bind, x),
  NI.use-site(print-use, print-global),
  NI.use-site(x-use, x),
  NI.use-site(foo-use, foo)]

check "a point finds the site holding it, its end included":
  index = NI.make-name-index(sites)
  index.atom-at(1, 4) is some(foo)
  index.atom-at(1, 7) is some(foo)
  index.atom-at(1, 8) is some(x)
  index.atom-at(1, 15) is some(print-global)
  index.atom-at(1, 18) is some(x)
  index.atom-at(2, 1) is some(foo)
end

check "a point outside every site finds nothing":
  index = NI.make-name-index(sites)
  index.atom-at(1, 0) is none
  index.atom-at(1, 10) is none
  index.atom-at(1, 22) is none
  index.atom-at(3, 0) is none
  NI.empty-index.atom-at(1, 0) is none
end

check "definitions hold each atom's binding sites in source order, in the lookup or not":
  index = NI.make-name-index(sites)
  index.definitions.get(foo.key()) is some([list: foo-bind])
  index.definitions.get(x.key()) is some([list: x-bind])
  index.definitions.get(print-global.key()) is none
  contract-name = at(1, 0, 0, 3, 3)
  whole-line = at(1, 0, 0, 24, 24)
  g = A.s-atom("g", 3)
  more = NI.make-name-index(link(NI.binding-site(contract-name, foo), link(NI.binding-site(whole-line, g), sites)))
  more.definitions.get(foo.key()) is some([list: contract-name, foo-bind])
  more.definitions.get(g.key()) is some([list: whole-line])
end

check "repeated sites count once, and sites without a srcloc not at all":
  index = NI.make-name-index(sites + [list:
      NI.use-site(x-use, x),
      NI.use-site(S.builtin("generated"), foo)])
  index.sites-of(x) is [list: x-bind, x-use]
  index.sites-of(foo) is [list: foo-bind, foo-use]
end

atoms = [list: A.s-atom("a", 10), A.s-atom("b", 11), A.s-atom("c", 12)]

fun random-site() -> NI.NameSite:
  start = num-random(30)
  stop = start + 1 + num-random(10)
  NI.use-site(at(1, start, start, stop, stop), atoms.get(num-random(3)))
end

fun overlap(s :: NI.NameSite, t :: NI.NameSite) -> Boolean:
  (s.l.start-char < t.l.end-char) and (t.l.start-char < s.l.end-char)
end

fun strictly-holds(outer :: NI.NameSite, inner :: NI.NameSite) -> Boolean:
  (outer.l <> inner.l)
    and (outer.l.start-char <= inner.l.start-char)
    and (inner.l.end-char <= outer.l.end-char)
end

fun random-nested-sites() -> List<NI.NameSite>:
  doc: "Sites that pairwise nest or are apart, as AST locs are; some share a span with another atom."
  for fold(acc from empty, i from range(0, 12)):
    s = random-site()
    if acc.all(lam(t): not(overlap(s, t)) or strictly-holds(s, t) or strictly-holds(t, s) or (s.l == t.l) end):
      if num-random(4) == 0: link(NI.use-site(s.l, atoms.get(num-random(3))), link(s, acc))
      else: link(s, acc)
      end
    else: acc
    end
  end
end

fun lookup-spec(given :: List<NI.NameSite>, p :: Number) -> Option<A.Name>:
  doc: ```
       The atom of the site holding p, its end included, among the sites that
       every other site misses or strictly holds; of two such, the later one.
       ```
  fun same(s, t): (s.l == t.l) and (s.atom == t.atom) end
  in-lookup = for filter(s from given):
    given.all(lam(t): same(s, t) or not(overlap(s, t)) or strictly-holds(t, s) end)
  end
  holding = in-lookup.filter(lam(s): (s.l.start-char <= p) and (p <= s.l.end-char) end)
  for fold(found from none, s from holding):
    cases(Option) found:
      | none => some(s)
      | some(f) => if s.l.start-char > f.l.start-char: some(s) else: found end
    end
  end.and-then(_.atom)
end

check "the lookup holds just the sites every other site misses or strictly holds":
  num-random-seed(1307)
  wrong = for L.filter-map(i from range(0, 300)):
    given = random-nested-sites()
    index = NI.make-name-index(given)
    points = range(0, 41).filter(lam(p): index.atom-at(1, p) <> lookup-spec(given, p) end)
    if is-empty(points): none else: some({given; points}) end
  end
  wrong is empty
end

check "no two lookup sites overlap, whatever the sites":
  num-random-seed(1308)
  wrong = for L.filter-map(i from range(0, 300)):
    kept = raw-array-to-list(NI.make-name-index(range(0, 12).map(lam(j): random-site() end)).sites)
    clashes = kept.filter(lam(s): kept.any(lam(t): (s <> t) and overlap(s, t) end) end)
    if is-empty(clashes): none else: some(clashes) end
  end
  wrong is empty
end
fun resolved-index(lines :: List<String>) -> NI.NameIndex block:
  locator = C.string-to-named-locator(lines.join-str("\n"), "name-index-test")
  var resolved = none
  CL.compile-program(CL.compile-worklist(CLI.module-finder, locator, CLI.default-test-context),
    CS.default-compile-options.{
      collect-all: true,
      method on-compile(self, compiled, loadable, trace) block:
        when compiled.uri() == locator.uri():
          resolved := trace.find(lam(p): p.name == "Resolved names" end)
        end
        loadable
      end
    })
  resolved.value.result.name-index
end

fun name-at(index :: NI.NameIndex, line :: Number, col :: Number) -> Option<String>:
  index.atom-at(line, col).and-then(_.toname())
end

fun spans-of-name-at(index :: NI.NameIndex, line :: Number, col :: Number) -> List<{Number; Number; Number}>:
  index.sites-of(index.atom-at(line, col).value)
    .map(lam(l): {l.start-line; l.start-column; l.end-column} end)
end

check "resolve-names records binders, uses, type names and a contract's name":
  index = resolved-index([list:
      "x :: Number",
      "x = 1",
      "fun f(y): y + x end",
      "f(x)"])
  name-at(index, 1, 0) is some("x")
  name-at(index, 1, 5) is some("Number")
  name-at(index, 2, 2) is none
  name-at(index, 3, 6) is some("y")
  name-at(index, 3, 10) is some("y")
  name-at(index, 3, 14) is some("x")
  name-at(index, 4, 0) is some("f")
  spans-of-name-at(index, 4, 2) is [list: {1; 0; 1}, {2; 0; 1}, {3; 14; 15}, {4; 2; 3}]
end

check "a where block's names resolve once":
  index = resolved-index([list:
      "fun f(n):",
      "  n + 1",
      "where:",
      "  m = 2",
      "  f(m) is 3",
      "end"])
  name-at(index, 4, 2) is some("m")
  name-at(index, 5, 2) is some("f")
  spans-of-name-at(index, 5, 4) is [list: {4; 2; 3}, {5; 4; 5}]
end

check "provided names are uses":
  index = resolved-index([list:
      "provide { g: f } end",
      "provide-types { T :: T }",
      "type T = Number",
      "fun f(): 1 end"])
  name-at(index, 1, 13) is some("f")
  name-at(index, 2, 21) is some("T")
  spans-of-name-at(index, 2, 21) is [list: {2; 21; 22}, {3; 5; 6}]
end
