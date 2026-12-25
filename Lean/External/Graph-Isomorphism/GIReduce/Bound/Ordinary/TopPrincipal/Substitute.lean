module

public import GIReduce.Bound.Ordinary.TopPrincipal.Finish

@[expose] public section

/-!
# Substitution of the homogeneous service

All ordered pairs use the same restricted group and packing. Exactness
is required on the requests that actually occurred. Request and work
bounds count repetitions even when a reply is incorrect.
-/

namespace GI.Faithful.Ordinary.TopPrincipal

open GI.Bound GI.Tables Elementary

variable {d p a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}

abbrev Leaf (F : Frame j) (c : Rules) (N : GI.Vector.Affine.Frame.{0,0} p P d) (a R : ℕ) :=
  (C : N.Restriction) → C.child.Packing C.child.initial a R → C.child.VectorPair →
    Query (fun u : F.Request c => u.val.Reply) C.child.Raw

variable (A : Leaf F c N a R) (C : N.Restriction)
    (B : C.child.Packing C.child.initial a R) (x : N.VectorPair)

def collect : Query (fun u : F.Request c => u.val.Reply) C.Grid :=
  (C.batch x.source x.target).substitute (A C B)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem collect_good
    (hA : ∀ C B y, (∀ u ∈ (A C B y).requests f, u.val.Good (f u)) →
      y.Good ((A C B y).run f))
    (hf : ∀ u ∈ (collect A C B x).requests f, u.val.Good (f u)) :
    C.GoodGrid x.source x.target ((collect A C B x).run f) := by
  rw [collect,Query.run_substitute]
  apply C.batch_exact
  intro y hy
  exact hA C B y fun u hu => hf u (by
    rw [collect,Query.requests_substitute]
    exact List.mem_flatMap.mpr ⟨y,hy,hu⟩)

theorem collect_priced {u v : Monomial} (hz : N.Bounds (j.single hd).measure)
    (hA : ∀ C B y, (A C B y).localCost f ≤ u.eval (Scales.mk d).F j.measure ∧
      ((A C B y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (collect A C B x).localCost f ≤ N.dimension ^ 2 * u.eval (Scales.mk d).F j.measure ∧
    ((collect A C B x).requests f).length ≤ N.dimension ^ 2 * v.eval (Scales.mk d).P j.measure := by
  rw [collect,Query.localCost_substitute,Query.requests_substitute]
  obtain ⟨hw,hc,_⟩ := C.batch_bound x.source x.target (Query.induced (A C B) f) hz
  rw [Nat.eq_zero_of_le_zero hw,zero_add]
  exact ⟨(Query.map_sum_le _ _ _ (fun y _ => (hA C B y).1)).trans (Nat.mul_le_mul_right _ hc),
    (Query.flatMap_length_le _ _ _ (fun y _ => (hA C B y).2)).trans (Nat.mul_le_mul_right _ hc)⟩

end GI.Faithful.Ordinary.TopPrincipal
