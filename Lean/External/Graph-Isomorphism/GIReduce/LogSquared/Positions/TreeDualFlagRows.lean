module

public import GIReduce.LogSquared.Positions.TreeDualFlagRun
public import GITheory.LogSquared.Classical.Tuples

@[expose] public section

/-! # Listing all subspaces by bounded tuples of forms -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
open GI.LogSquared.Classical.Twist.Data (tuples tuples_all tuples_size)
open Submodule

def slice (f : Fin (finrank F V) → Dual F V) : Submodule F V :=
  ⨅ i, LinearMap.ker (f i)

theorem mem_slice (f : Fin (finrank F V) → Dual F V) (x : V) :
    x ∈ slice f ↔ ∀ i, f i x = 0 := by
  simp only [slice,Submodule.mem_iInf,LinearMap.mem_ker]

theorem covers [Finite V] (U : Submodule F V) : ∃ f, slice f = U := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  let W := U.dualAnnihilator
  let _ : Module.Free F W := Module.Free.of_divisionRing F W
  let b := Module.finBasis F W
  have hw : finrank F W ≤ finrank F V :=
    (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
  let f := fun i : Fin (finrank F V) =>
    if h : i.val < finrank F W then (b ⟨_,h⟩).val else (0 : Dual F V)
  refine ⟨f,le_antisymm ?_ ?_⟩
  · intro x hx
    have zero := (mem_slice f x).mp hx
    suffices x ∈ W.dualCoannihilator by rwa [show W = U.dualAnnihilator from rfl,
      Subspace.dualAnnihilator_dualCoannihilator_eq] at this
    have eq : (Dual.eval F V x).comp W.subtype = 0 := by
      apply b.ext
      intro i
      have hz := zero (i.castLE hw)
      change (b i).val x = 0
      simpa only [f,Fin.val_castLE,dite_eq_left i.isLt] using hz
    exact (mem_dualCoannihilator x).mpr fun y hy =>
      DFunLike.congr_fun eq (⟨y,hy⟩ : W)
  intro x hx
  apply (mem_slice f x).mpr
  intro i
  unfold f
  split
  · exact (U.mem_dualAnnihilator _).mp (b _).property x hx
  rfl

def enumerate [Finite V] (l : List (Dual F V)) (full : ∀ y, y ∈ l) : Index F V where
  n := (tuples l (finrank F V)).length
  row i := slice ((tuples l (finrank F V)).get i)
  onto U := by
    obtain ⟨f,rfl⟩ := covers U
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp (tuples_all full _ f)
    exact ⟨i,congrArg slice eq⟩

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
