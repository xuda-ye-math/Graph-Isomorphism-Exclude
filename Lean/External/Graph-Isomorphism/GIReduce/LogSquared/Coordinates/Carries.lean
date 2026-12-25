module

public import GIReduce.LogSquared.Coordinates.ScanColumn

@[expose] public section

/-! # Keep translation columns in the original matrix representation -/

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

variable {ρ : SL(n+2,F) →* (V ≃ₗ[K] V)}
    {σ : SpecialLinearGroup (Unit ⊕ Ix m) F →* (V ≃ₗ[K] V)}

def Carries (ρ : SL(n+2,F) →* (V ≃ₗ[K] V)) (j : ℕ)
    (σ : SpecialLinearGroup (Unit ⊕ Ix m) F →* (V ≃ₗ[K] V)) :=
  ∀ (t k : ℕ) (v : Fin t → F) (a : SpecialLinearGroup (Unit ⊕ Ix m) F),
    Column (fun r => (labels m r).val) v k a →
      ∃ g : SL(n+2,F), Column Fin.val v (j+k) g ∧ ρ g = σ a

theorem initial (ρ : SL(n+2,F) →* (V ≃ₗ[K] V)) :
    Carries ρ 0 (ρ.comp (SpecialLinearGroup.reindex F (labels n)).toMonoidHom) := by
  intro t k v a h
  refine ⟨SpecialLinearGroup.reindex F (labels n) a,?_,rfl⟩
  intro r s
  have u := h ((labels n).symm r) ((labels n).symm s)
  simp only [Equiv.apply_symm_apply] at u
  rw [zero_add]
  exact u

theorem Carries.next {τ : SpecialLinearGroup (Unit ⊕ Ix (m+1)) F →* (V ≃ₗ[K] V)}
    (w : Carries ρ j τ) :
    Carries (m := m) ρ (j+1) ((Pair.ofFull τ).linear) := by
  intro t k v a h
  rw [add_assoc]
  exact w t (1+k) v (levi a) (liftColumn v a h)

def flat (v : Ix m → F) : Fin (m+1) → F := fun i => v ((order m).symm i)

theorem radicalColumn (v : Ix m → F) :
    Column (fun r => (labels m r).val) (flat v) 0 (radical (ofAdd v)) := by
  intro r s
  change (block v 1).val r s = coefficient (flat v) 0 (labels m r).val (labels m s).val
  rcases r with ⟨⟨⟩⟩ | r <;> rcases s with ⟨⟨⟩⟩ | s
  · rw [label_head]
    simp [block,coefficient]
  · rw [label_head,label_tail]
    simp [block,coefficient,Nat.one_add]
  · rw [label_head,label_tail]
    simp [block,coefficient,Nat.one_add,item,flat]
    omega
  · rw [label_tail,label_tail]
    simp [block,coefficient,Nat.one_add,Matrix.one_apply,Fin.val_inj]

end Descent

end GI.LogSquared.Coordinates.Native
end
