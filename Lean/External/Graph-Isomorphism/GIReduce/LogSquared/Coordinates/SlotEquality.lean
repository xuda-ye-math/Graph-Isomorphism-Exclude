module

public import GIReduce.LogSquared.Coordinates.SlotProjective

@[expose] public section

/-! # Equal conjugations have the same ordered representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module GI.Vector.Coordinates
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P] [Nontrivial N.V]

open ChiefSection.Action

theorem selected_eq {F G U : Type} [Field F] [DecidableEq F] [Group G]
    [AddCommGroup U] [Module F U] (ρ : LinearRight F G U)
    (g k : G) (b : List (End F U)) (c : Coordinates F (End F U))
    (h : ∀ A ∈ b, ρ.onEnd.act g A = ρ.onEnd.act k A) :
    selected ρ g b c = selected ρ k b c := by
  have he : liftTests ρ g b c = liftTests ρ k b c := by
    apply List.map_congr_left
    intro x hx
    rw [difference,difference,h _ (List.mem_product.mp hx).1]
  unfold selected solveLift
  rw [he]

omit [DecidableEq P] in
theorem same_conj (g k : C.slotFix i)
    (h : C.movingAut i g = C.movingAut i k) (A : RingAt C i) :
    ((C.fixedAction i).act g).conj A = ((C.fixedAction i).act k).conj A := by
  obtain ⟨u,hu⟩ := Normalized.proportional (C.fixedAction i) (C.movingAut i)
    (C.fixedKernel i) h
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := ((C.fixedAction i).act g).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hu, hu,
    map_smul,LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

theorem lift_eq (g k : C.slotFix i) (h : C.movingAut i g = C.movingAut i k) :
    lift C i g = lift C i k := by
  apply faithful C i
  rw [lift_read,lift_read]
  apply selected_eq
  intro A hA
  obtain ⟨_,⟨B,rfl⟩,rfl⟩ := (C.activeAlgebra_iff i A).mp (row_mem hA)
  have e := congrArg (C.refinement.algebra (.inl i)) (same_conj C i g k h B)
  erw [C.activeMotion_realizes, C.activeMotion_realizes] at e
  exact LinearMap.ext fun x => LinearMap.congr_fun e x

theorem action_eq (g k : C.slotFix i) (h : C.movingAut i g = C.movingAut i k) :
    action C i g = action C i k :=
  LinearEquiv.ext fun x => LinearMap.congr_fun (lift_eq C i g k h) x

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
