module

public import GIReduce.Table.Label.Cluster

@[expose] public section

/-!
# Terminal label solver

Pad the marked points with the missing point transporters. Compute a
complete coset for each cluster pair. The cached subset algorithm then
runs only on the clusters. The caller receives the full matching coset
in the original acting group.
-/

namespace GI.Tables.Label.Point

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    {M K : Subgroup H} (p : Point M K) (L : Side H I) (B : Side H J) (c : Grid H I J)

def padUnits (s : ℕ) :=
  p.size ^ 2 * (L.rows.length + B.rows.length + (p.size + 1) * (2 * s ^ 2 + 1))

def solve : Cmd R r t (Answer H) :=
  .charge (p.padUnits L B s * t.measure R ^ r.operation)
    ((p.clusterTable S r t hd (p.pad S L B c)).bind (Frontier.solve S r t hd))

variable (f : Replies R r t)

theorem solve_exact (hl : L.Distinct M) (hl' : L.Common K) (hr : B.Distinct M) (hr' : B.Common K)
    (hc : Rectangle (values c)) (hm : Moves L B (values c) M)
    (h : Valid f (p.solve S r t hd L B c)) :
    Exact ((p.solve S r t hd L B c).run f) (Match L B (values c)) := by
  rw [Valid,solve,Query.requests] at h
  have hv := (valid_bind f _ _).mp h
  have hp := p.pad_compatible S L B c hc hm
  have he := p.cluster_exact S r t hd _ f hp hv.1
  rw [solve,Query.run,Query.run_bind, ← p.pad_exact S L B c hl hl' hr hr' hm,
    ← p.layer.solutions, ← he]
  exact Frontier.solve_exact S r t hd _ p.outer f (he.symm ▸ p.layer.compatible hp) hv.2

theorem solve_small : Compact s ((p.solve S r t hd L B c).run f) := by
  rw [solve,Query.run,Query.run_bind]
  exact Frontier.solve_small _ _ _ _ _ _

end GI.Tables.Label.Point
