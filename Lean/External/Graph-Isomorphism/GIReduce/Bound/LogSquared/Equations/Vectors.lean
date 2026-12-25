module

public import GIReduce.Bound.LogSquared.Equations.Allowance
public import GIReduce.Bound.Ordinary.TopPrincipal.Request
public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Charging a linear comparison once and deciding zero pairs locally
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {p l s M : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (D : Affine.Rows seed l) (T : Numbered d s N.G)

structure Linear (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (R : Frame j) (c : Rules) (w u work calls : ℕ) where
  run : N.VectorPair → Dialogue R c w u N.Raw
  correct : ∀ v f, Checks f (run v) → v.Good ((run v).run f)
  price : ∀ v f, (run v).localCost f ≤ work ∧ ((run v).requests f).length ≤ calls

namespace Linear
variable (B : Linear N R c w u work calls) (v t : N.V) (f : Inputs R c w u)

def compare : Dialogue R c w u N.Clipped := (N.onePair v t).substitute B.run

theorem exact (h : Checks f (B.compare v t)) :
    Tables.Exact ((B.compare v t).run f).data {g | N.action.act g v = t} := by
  rw [compare,Query.run_substitute]
  apply N.onePair_exact
  intro a ha
  apply B.correct
  intro z hz
  apply h
  rw [compare,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨a,ha,hz⟩

theorem priced :
    (B.compare v t).localCost f ≤ work ∧ ((B.compare v t).requests f).length ≤ calls := by
  rw [compare,Query.localCost_substitute,Query.requests_substitute,N.onePair_work,Nat.zero_add]
  have hn := N.onePair_count v t (Query.induced B.run f)
  exact ⟨(Query.map_sum_le _ _ _ (fun a _ => (B.price a f).1)).trans
      ((Nat.mul_le_mul_right _ hn).trans_eq (one_mul _)),
    (Query.flatMap_length_le _ _ _ (fun a _ => (B.price a f).2)).trans
      ((Nat.mul_le_mul_right _ hn).trans_eq (one_mul _))⟩

end Linear


end GI.LogSquared.Wide.Equations
end
