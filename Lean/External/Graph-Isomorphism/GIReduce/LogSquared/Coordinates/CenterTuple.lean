module

public import GIReduce.LogSquared.Coordinates.Directions

@[expose] public section

/-! # Access the translation with the first prime-field coordinate removed -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Coordinates.Native.Readout
open Matrix Module Multiplicative
open scoped MatrixGroups

namespace Descent

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {n m j t : ℕ}

open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] [Fintype F] [Algebra (ZMod p) F]

variable (w : CoverTable F) (l : Dual (ZMod p) F) (τ : Full (m+1) F K V)

def centered (l : Dual (ZMod p) F) (v : Fin (m+2) → F) : Fin (m+2) → F :=
  fun i => v i - (l (v 0)).val • (1 : F)

def move (τ : Full (m+1) F K V) (v : Fin (m+2) → F) :=
  (Pair.ofFull (ι := Unit ⊕ Ix m) τ).translation (ofAdd (toTail m v))

omit [Fintype F] in
theorem centered_tail (v : Fin (m+2) → F) :
    toTail m (centered l v) =
      toTail m v - coordinate l (toTail m v) • (fun _ => (1 : F)) := by
  have hz : labels m (first (Ix m)) = 0 := Fin.ext (label_head m)
  have he : coordinate l (toTail m v) = l (v 0) := by
    change l (v (labels m (first (Ix m)))) = _
    rw [hz]
  rw [he]
  ext r
  change v _ - (l (v 0)).val • (1 : F) = v _ - l (v 0) • (1 : F)
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]

omit [Fintype F] in
theorem column_move (ρ : SL(n+2,F) →* (V ≃ₗ[K] V)) (h : Carries ρ j τ)
    (v : Fin (m+2) → F) :
    ∃ g : SL(n+2,F), Column Fin.val v j g ∧ ρ g = move τ v := by
  have a := h (m+2) 0 (flat (m := m+1) (toTail m v)) _ (radicalColumn (m := m+1) (toTail m v))
  rw [flat_tail] at a
  exact a

def collected (w : CoverTable F) (l : Dual (ZMod p) F) (τ : Full (m+1) F K V) (x : V) :=
  ∑ i : Fin (directions w m).length, move τ (centered l ((directions w m).get i)) x

theorem collected_eq (x : V) :
    collected w l τ x =
      gather (Pair.ofFull (ι := Unit ⊕ Ix m) τ).translation (coordinate (ι := Ix m) l) (fun _ => 1) x := by
  rw [gather_apply]
  apply Fintype.sum_equiv (directionIndex w m)
  intro i
  unfold move
  rw [centered_tail]
  rfl

end Descent

end GI.LogSquared.Coordinates.Native
end
