module

public import GIE.Positions.Characters
public import Isomorphism.LogSquared.LeafRAM.SlotProduct

@[expose] public section

/-! # Forcing scalar action on an elementary slot -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)

theorem narrow {w : ℕ} (h : w < 2) {K : Type} [Field K]
    (L : (Fin w → K) ≃ₗ[K] (Fin w → K)) :
    ∃ c : Kˣ, ∀ v, L v = (c : K) • v := by
  have : Subsingleton (Fin w) := ⟨fun i j => Fin.ext (by omega)⟩
  rcases Nat.eq_zero_or_pos w with hw|hw
  · subst w
    exact ⟨1,fun _ => Subsingleton.elim _ _⟩
  let i : Fin w := ⟨0,hw⟩
  let u : Fin w → K := fun _ => 1
  have hne : L u i ≠ 0 := by
    intro ha
    have h₀ : L u = 0 := funext fun j => by rw [Subsingleton.elim j i]; exact ha
    exact one_ne_zero (congrFun (L.map_eq_zero_iff.mp h₀) i)
  refine ⟨Units.mk0 _ hne,fun v => ?_⟩
  have hv : v i • u = v := funext fun j => by rw [Subsingleton.elim j i]; exact mul_one _
  conv => lhs; arg 2; rw [← hv]
  rw [map_smul]
  ext j
  rw [Subsingleton.elim j i]
  exact mul_comm _ _

theorem elementary (j : x.chief.otherSlots) :
    ∃ H : Subgroup x.last.child.G,
      H.index ≤ (x.otherWidth j ^ 2) ^ (Nat.log 2 (x.otherWidth j ^ 2)+1) ∧
      ∀ g ∈ H, ∃ c : x.scalarˣ, ∀ v, x.chief.nativeSystem.lift g j.val v = (c : x.scalar) • v := by
  by_cases h : 2 ≤ x.otherWidth j
  · let A := x.chief.nativeAction j.val h
    let f := ChiefSection.conjugation (x.chief.lower j.val).group (x.chief.upper j.val).group
    have : NeZero (x.chief.nativeDim j.val) := ⟨x.chief.native_nonzero j.val⟩
    have s := stationary A.τ A.σ f A.full A.normalized
    rw [show A.σ = _ from x.chief.nativeAction_motion j.val h,x.chief.section_size j h] at s
    exact s
  · have hw := Nat.pos_of_ne_zero (x.chief.native_nonzero j.val)
    exact ⟨⊤,by rw [Subgroup.index_top]; exact Nat.one_le_pow _ _ (Nat.pow_pos hw),
      fun g _ => narrow (not_le.mp h) _⟩

end GIE.Positions
