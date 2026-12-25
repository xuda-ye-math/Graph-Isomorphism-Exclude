module

public import GIReduce.Bound.LogSquared.Equations.Network
public import GIReduce.Bound.LogSquared.Central.Batch

@[expose] public section

/-!
# Simultaneous vector comparison on the last homogeneous restriction
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable (C : N.Restriction) (B : Linear C.child R c w u work calls)
    (x : N.VectorPair) (f : Inputs R c w u)

def fill : Dialogue R c w u C.Grid := (C.batch x.source x.target).substitute B.run

theorem fill_exact (hf : Checks f (fill C B x)) :
    C.GoodGrid x.source x.target ((fill C B x).run f) := by
  rw [fill,Query.run_substitute]
  apply C.batch_exact
  intro z hz
  apply B.correct
  intro q hq
  apply hf
  rw [fill,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨z,hz,hq⟩

theorem fill_price (hb : N.Bounds n) :
    (fill C B x).localCost f ≤ N.dimension ^ 2 * work ∧
      ((fill C B x).requests f).length ≤ N.dimension ^ 2 * calls := by
  rw [fill,Query.localCost_substitute,Query.requests_substitute]
  obtain ⟨hw,hc,_⟩ := C.batch_bound x.source x.target (Query.induced B.run f) hb
  rw [Nat.eq_zero_of_le_zero hw,zero_add]
  exact ⟨(Query.map_sum_le _ _ _ (fun z _ => (B.price z f).1)).trans
      (Nat.mul_le_mul_right _ hc),
    (Query.flatMap_length_le _ _ _ (fun z _ => (B.price z f).2)).trans
      (Nat.mul_le_mul_right _ hc)⟩


end GI.LogSquared.Wide.VectorRoute
end
