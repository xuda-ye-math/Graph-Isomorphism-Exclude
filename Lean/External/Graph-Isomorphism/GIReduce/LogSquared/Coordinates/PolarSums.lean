module

public import GIReduce.LogSquared.Coordinates.Directions
public import GIReduce.LogSquared.Coordinates.PolarSteps

@[expose] public section

/-! # Evaluate a rational projector in the inherited order of the residual space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Models Module Multiplicative
namespace TensorIndex

variable {p : ℕ} [Fact p.Prime] {W K M : Type} [AddCommGroup W]
    [Module (ZMod p) W] [Field K] [AddCommGroup M] [Module K M]
    (ρ : Multiplicative W →* (M ≃ₗ[K] M)) (l : Dual (ZMod p) W) (a : W)

def polarGather (w : CoverTable W) (x : M) :=
  ∑ j : Fin w.rows.length, act ρ (w.rows.get j - l (w.rows.get j) • a) x

def polarDifferences (p : ℕ) [Fact p.Prime] [Module (ZMod p) W] (x : M) :=
  ∑ j : Fin p, (x - act ρ (Descent.primeIndex p j • a) x)

theorem polarGather_eq [Fintype W] (w : CoverTable W) (x : M) :
    polarGather ρ l a w x = gather ρ l a x := by
  let e : Fin w.rows.length ≃ W := Equiv.ofBijective w.rows.get
    ⟨List.nodup_iff_injective_get.mp w.unique, fun y => List.mem_iff_get.mp (w.all y)⟩
  rw [gather_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem polarDifferences_eq (x : M) :
    polarDifferences ρ a p x = p • x - avg ρ p a x := by
  rw [polarDifferences,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  exact congrArg (p • x - ·) (Fintype.sum_equiv (Descent.primeIndex p) _ _ fun _ => rfl)

theorem polarProject_eq [Fintype W] (w : CoverTable W) (x : M) :
    project ρ l a x = polarDifferences ρ a p (polarGather ρ l a w x) := by
  rw [project_apply,polarDifferences_eq,polarGather_eq]

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
