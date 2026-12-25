module

public import GIReduce.LogSquared.Coordinates.Prefixes

@[expose] public section

/-! # Locate each scan pass in the original action -/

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

variable (ρ : SL(n+2,F) →* (V ≃ₗ[K] V))

def original (ρ : SL(n+2,F) →* (V ≃ₗ[K] V)) : Full n F K V :=
  ρ.comp (SpecialLinearGroup.reindex F (labels n)).toMonoidHom

variable {p : ℕ} [Fact p.Prime] [Fintype F] [Algebra (ZMod p) F] [DecidableEq V]
    (l : Dual (ZMod p) F)

theorem stage (σ : Full m F K V) (s : List V) (h : Carries ρ j σ)
    (r : ℕ) (hr : r < m) :
    ∃ k : ℕ, k + 1 + r = m ∧ ∃ τ : Full (k+1) F K V, Carries ρ (j+r) τ ∧
      rounds l m σ s (r+1) = advance l τ (rounds l m σ s r) := by
  induction r generalizing j m s with
  | zero =>
    cases m with
    | zero => omega
    | succ k =>
      exact ⟨k,rfl,σ,h,(beginning l (dropHead σ) (advance l σ s))⟩
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨k,hk,τ,w,he⟩ := ih (j := j+1) (m := m) (dropHead σ) (advance l σ s)
        h.next (by omega)
      refine ⟨k,by omega,τ,?_,he⟩
      rwa [show j + (r + 1) = j + 1 + r by omega]

def rows (s : List V) (r : ℕ) := rounds l n (original ρ) s r

theorem rowStep (s : List V) (r : Fin n) :
    ∃ k : ℕ, k + 1 + r.val = n ∧ ∃ τ : Full (k+1) F K V, Carries ρ r.val τ ∧
      rows ρ l s (r.val+1) = advance l τ (rows ρ l s r.val) := by
  simpa only [zero_add,rows,original] using stage ρ l (original ρ) s (initial ρ) r.val r.isLt

theorem selected (s : List V) :
    vector l (labels n) ρ s = (rows ρ l s n).find? (fun x => decide (x ≠ 0)) := by
  rw [rows,finish]
  rfl

end Descent

end GI.LogSquared.Coordinates.Native
end
