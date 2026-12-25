module

public import GITheory.Group.Height.Outer.PSp.Recognize.Radical
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-!
# Unipotence and nonzero fixed displacement

An element of order dividing the characteristic is unipotent on the
cover. On an invariant line its eigenvalue must be one. Unless the
element is the identity, its displacement space contains a nonzero
fixed vector.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {g : Sp ℓ}

theorem nilpotent {p : ℕ} [Fact p.Prime] [CharP F p] (hg : g^p = 1) :
    IsNilpotent (delta g) := by
  let _ : CharP (Module.End F (E × E)) p :=
    charP_of_injective_ringHom (algebraMap F (Module.End F (E × E))).injective p
  have he (n : ℕ) : g.val.toLinearMap ^ n = (g^n).val.toLinearMap := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ,pow_succ,ih]; rfl
  refine ⟨p,?_⟩
  change (g.val.toLinearMap - (1 : Module.End F (E × E)))^p = 0
  rw [sub_pow_char_of_commute _ (Commute.one_right _),he,hg,one_pow]
  exact sub_self _

theorem fixed_of_smul (hn : IsNilpotent (delta g)) {v : E × E} {c : F}
    (he : g.val v = c • v) : g.val v = v := by
  have h (n : ℕ) : (delta g ^ n) v = (c-1)^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,delta_apply,he,
        show c • v - v = (c-1) • v by rw [sub_smul,one_smul],smul_smul,pow_succ]
  obtain ⟨n,hz⟩ := hn
  have hv := h n
  rw [hz,LinearMap.zero_apply] at hv
  rcases smul_eq_zero.mp hv.symm with hc|hv'
  · rw [he,sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc),one_smul]
  rw [hv',map_zero]

theorem radical_ne (hg : g ≠ 1) (hn : IsNilpotent (delta g)) :
    radical g ≠ ⊥ := by
  intro h
  have descend (k : ℕ) (hk : delta g ^ (k+1) = 0) : delta g = 0 := by
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      apply ih
      apply LinearMap.ext
      intro x
      change (delta g ^ (k+1)) x ∈ (⊥ : Submodule F (E × E))
      rw [← h]
      constructor
      · change delta g ((delta g ^ (k+1)) x) = 0
        rw [← mul_apply_eq_comp,← pow_succ',hk,LinearMap.zero_apply]
      · rw [pow_succ',mul_apply_eq_comp]
        exact LinearMap.mem_range_self _ _
  obtain ⟨n,he⟩ := hn
  have hd := descend n (by rw [pow_succ,he,zero_mul])
  apply hg
  apply Symplectic.ext
  intro x
  exact sub_eq_zero.mp (show delta g x = 0 by rw [hd,LinearMap.zero_apply])

theorem rank_pos [Module.Finite F E] (hg : g ≠ 1) (hn : IsNilpotent (delta g)) :
    0 < finrank F (radical g) :=
  Nat.pos_of_ne_zero (fun h => radical_ne hg hn (Submodule.finrank_eq_zero.mp h))

end GI.Height.OuterBudget.Symp.Recognize
