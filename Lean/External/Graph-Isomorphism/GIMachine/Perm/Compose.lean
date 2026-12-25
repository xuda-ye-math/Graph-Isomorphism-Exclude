module

public import GIMachine.Perm.Pair

@[expose] public section

/-!
# A cubic bit bound for permutation composition

The machine reads the two input tables in application order. The output
is the permutation table for their forward composition. Every access and
the loading and writing of both records are charged.
-/

namespace GI.RAM

def applyPair : Program := .seq (access 8 3 5 6) (access 0 3 5 6)

def compose : Program :=
  .seq preparePair (.seq (writeEntries applyPair) (prependUnary 7 1))

variable {n : Nat} (σ τ : Equiv.Perm (Fin n))

theorem permutation_size : ((Codec.permutation n).put σ).length ≤ (n + 1)^2 :=
  (Codec.permutation_length_le _).trans (le_of_eq (by ring))

theorem operands_size : (operands σ τ).length ≤ 2 * (n + 1)^2 := by
  rw [operands, List.length_append, two_mul]
  exact Nat.add_le_add (permutation_size _) (permutation_size _)

theorem entries_size : (entries σ).length ≤ (n + 1)^2 := by
  have h := permutation_size σ
  rw [permutation_put, List.length_append] at h
  exact le_trans (Nat.le_add_left ..) h

theorem applyPair_spec : ComputesEntry (prepared σ τ) applyPair (σ.trans τ)
    (57 * (n + 1)^2 + 23) := by
  let s := prepared σ τ
  have h₅ : s.reg 5 = [] := rfl
  have h₆ : s.reg 6 = [] := rfl
  have h₈ : s.reg 8 = operands σ τ := rfl
  have h₀ : s.reg 0 = (Codec.permutation n).put τ := rfl
  have op := (computes_at (i := 8) (by decide) σ _ h₈ h₅ h₆).trans
    (computes_at (i := 0) (by decide) τ [] (by rw [List.append_nil]; exact h₀) h₅ h₆)
  intro t ht h4 i hi
  obtain ⟨c, e, b⟩ := op _ ht h4 i hi
  rw [h₈, h₀] at b
  exact ⟨c, e, by have := operands_size σ τ; have := permutation_size τ; omega⟩

theorem compose_run : RunsIn compose (operands σ τ)
    ((Codec.permutation n).put (σ.trans τ)) (128 * (n + 2)^3) := by
  obtain ⟨t, body, time⟩ := writeEntries_exec (applyPair_spec σ τ) _ (.refl _) n le_rfl
    rfl rfl rfl
  rw [firstEntries_self] at body
  have exec := (preparePair_exec σ τ).seq (body.seq
    (prependUnary_exec _ (show 7 ≠ 1 by decide) n (by simp [prepared])))
  refine ⟨_, _, exec.halts, ?_, ?_⟩
  · simp [prepared, State.initial, permutation_put]
  · have hl := operands_size σ τ
    have he := entries_size σ
    have ho := permutation_size (σ.trans τ)
    unfold prepareCost
    ring_nf at time hl he ho ⊢
    omega

theorem compose_perm_run : RunsIn compose (operands σ τ)
    ((Codec.permutation n).put (τ * σ)) (128 * (n + 2)^3) :=
  compose_run σ τ

theorem compose_right_run {G : Type} [Group G] (ρ : RightAction G (Fin n)) (g h : G) :
    RunsIn compose (operands (ρ.actEquiv g) (ρ.actEquiv h))
      ((Codec.permutation n).put (ρ.actEquiv (g * h))) (128 * (n + 2)^3) := by
  rw [ρ.actEquiv_mul]
  exact compose_perm_run _ _

end GI.RAM
