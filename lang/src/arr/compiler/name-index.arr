provide *
provide-types *

import ast as A
import srcloc as S
import string-dict as SD
import lists as L

data NameSite:
  | binding-site(l :: A.Loc, atom :: A.Name)
  | use-site(l :: A.Loc, atom :: A.Name)
end

fun starts-by(l :: A.Loc, line :: Number, col :: Number) -> Boolean:
  (l.start-line < line) or ((l.start-line == line) and (l.start-column <= col))
end

fun ends-by(l :: A.Loc, line :: Number, col :: Number) -> Boolean:
  (l.end-line > line) or ((l.end-line == line) and (l.end-column >= col))
end

fun holds(outer :: A.Loc, inner :: A.Loc) -> Boolean:
  (outer.start-char <= inner.start-char) and (inner.end-char <= outer.end-char)
end

fun before(a :: NameSite, b :: NameSite) -> Boolean:
  doc: ```
       Start first, then the longer span, so a site comes before every site it
       holds; then the atom, so a repeated site is next to its repeat.
       ```
  ask:
    | a.l.start-char <> b.l.start-char then: a.l.start-char < b.l.start-char
    | a.l.end-char <> b.l.end-char then: a.l.end-char > b.l.end-char
    | otherwise: a.atom.key() < b.atom.key()
  end
end

fun drops(a :: NameSite, b :: NameSite) -> {Boolean; Boolean}:
  doc: ```
       Which of two neighbouring, distinct sites (a before b) stay out of the
       lookup. The one holding the other goes: a function's, a data type's or
       a generated name's binding takes its whole construct's loc. Equal spans
       (so different atoms) and partial overlaps both go. A site overlapping
       any later site overlaps the next one, so the sites left never overlap.
       ```
  ask:
    | b.l.start-char >= a.l.end-char then: {false; false}
    | a.l == b.l then: {true; true}
    | holds(a.l, b.l) then: {true; false}
    | otherwise: {true; true}
  end
end

data NameIndex:
  | name-index(
      sites :: RawArray<NameSite>,
      definitions :: SD.StringDict<List<A.Loc>>)
sharing:
  method atom-at(self, line :: Number, col :: Number) -> Option<A.Name>:
    doc: ```
         The atom of the lookup site holding (line, col), its end included, as
         a cursor just after a name is on it; where one site ends and the next
         starts, the next.
         ```
    fun last-starting-by(lo, hi):
      if lo >= hi: lo - 1
      else:
        mid = num-floor((lo + hi) / 2)
        if starts-by(raw-array-get(self.sites, mid).l, line, col): last-starting-by(mid + 1, hi)
        else: last-starting-by(lo, mid)
        end
      end
    end
    i = last-starting-by(0, raw-array-length(self.sites))
    if i < 0: none
    else:
      site = raw-array-get(self.sites, i)
      if ends-by(site.l, line, col): some(site.atom) else: none end
    end
  end,
  method sites-of(self, atom :: A.Name) -> List<A.Loc>:
    doc: "The locs of the atom's lookup sites, in source order."
    for L.filter-map(s from raw-array-to-list(self.sites)):
      if s.atom.key() == atom.key(): some(s.l) else: none end
    end
  end
end

fun make-name-index(sites :: List<NameSite>) -> NameIndex:
  doc: ```
       Sorts the sites (see before), keeping one of each repeated (loc, atom)
       and none whose loc isn't a srcloc, and leaves out of the lookup the
       sites drops picks, so no two lookup sites overlap. Definitions keep
       every binding site.
       ```
  sorted = sites
    .filter(lam(s): S.is-srcloc(s.l) end)
    .sort-by(before, same-site)
  distinct = for fold(acc from empty, s from sorted):
    if is-link(acc) and same-site(acc.first, s): acc else: link(s, acc) end
  end.reverse()
  pair-drops = cases(List) distinct:
    | empty => empty
    | link(_, rest) => L.map2(drops, distinct, rest)
  end
  out-by-next = pair-drops.map(lam(p): p.{0} end) + [list: false]
  out-by-previous = link(false, pair-drops.map(lam(p): p.{1} end))
  kept = for L.fold3(acc from empty, s from distinct, by-next from out-by-next, by-previous from out-by-previous):
    if by-next or by-previous: acc else: link(s, acc) end
  end
  definitions = for fold(defs from [SD.string-dict:], s from distinct.filter(is-binding-site)):
    k = s.atom.key()
    defs.set(k, defs.get(k).or-else(empty) + [list: s.l])
  end
  name-index(raw-array-from-list(kept.reverse()), definitions)
end

fun same-site(a :: NameSite, b :: NameSite) -> Boolean:
  (a.l == b.l) and (a.atom.key() == b.atom.key())
end

empty-index = make-name-index(empty)
