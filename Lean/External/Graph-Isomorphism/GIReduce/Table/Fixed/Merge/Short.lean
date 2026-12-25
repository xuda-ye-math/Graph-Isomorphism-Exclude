module

public import GIReduce.Table.Fixed.Merge.Scope

@[expose] public section

/-!
# Short child orbits inside a fixed-series merge

The child set is already aligned by the parent transporter. A successful
matching yields one wreath intersection on the original base. Reading
its answer in the stabilizer uses only the known inverse of the fixed
embedding. The failure branch asks no question.
-/

namespace GI.Tables.Fixed.Scope

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n m : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G)
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (c : Cells H n) (u : H)
    (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment)

abbrev shortRequest : r.Request R t :=
  let w := p.request S.base a c u hd z
  ⟨S.rebase w.overBase, w.allowed _ _⟩

def shortSend : Cmd R r t (Answer H) :=
  let q := S.shortRequest r t p a c u hd z
  let w := p.request S.base a c u hd z
  .charge ((q.val.measure R + p.reserve (s := s) a) * t.measure R ^ r.operation)
    (.ask q fun b => .done (p.read S.base a c u hd z (S.readReply w.overBase b)))

def shortUnits := m * (2 * S.base.gens.length) + (p.children a).points.length ^ 2 + 1

def short : Cmd R r t (Answer H) :=
  .charge (S.shortUnits p a * t.measure R ^ r.operation)
    (match h : (p.grid a c u).find with
    | none => .done none
    | some _ => S.shortSend r t p a c u hd ((p.grid a c u).success h))

variable (f : Replies R r t)

theorem shortSend_exact (hc : Rectangle (entries c))
    (h : Valid f (S.shortSend r t p a c u hd z)) :
    Exact ((S.shortSend r t p a c u hd z).run f) (p.table (entries c) a (σ.act a u)) := by
  let q := S.shortRequest r t p a c u hd z
  let w := p.request S.base a c u hd z
  exact p.read_exact S.base a c u hd z hc _ (S.readReply_good w.overBase _
    (h q List.mem_cons_self))

theorem short_exact (hc : Rectangle (entries c))
    (h : Valid f (S.short r t p a c u hd)) :
    Exact ((S.short r t p a c u hd).run f) (p.table (entries c) a (σ.act a u)) := by
  rw [Valid, short, Query.requests] at h
  rw [short, Query.run]
  revert h
  split
  · exact fun _ => (p.matching_failure a c u hc ‹_›).symm
  · exact S.shortSend_exact r t p a c u hd _ f hc

theorem short_compact : Compact s ((S.short r t p a c u hd).run f) := by
  rw [short, Query.run]
  split
  · exact fun _ h => by contradiction
  · exact shrink_compact S.base _

end GI.Tables.Fixed.Scope
