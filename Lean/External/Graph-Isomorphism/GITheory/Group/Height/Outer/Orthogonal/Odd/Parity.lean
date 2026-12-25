module

public import GITheory.Group.Orthogonal.Decompose

@[expose] public section

/-!
# The singular polar form of a nonsingular quadratic space

A nonzero polar radical vector has nonzero quadratic value. It forces
characteristic two and lets us adjust the quadratic value of any vector
by an arbitrary amount. In dimension at least two this supplies a
hyperbolic plane. Its complement retains the polar radical vector.
-/

namespace GI.Height.OuterBudget.Quad.OddSpace

open QuadraticMap Module GI.Orthogonal

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} {u : V}

theorem value_ne_zero (hQ : Q.radical = ⊥) (hu : u ≠ 0)
    (hr : ∀ v, polar Q u v = 0) : Q u ≠ 0 := by
  intro he
  apply hu
  apply (Submodule.eq_bot_iff _).mp hQ
  apply mem_radical_iff'.mpr
  exact ⟨he,fun v => by rw [QuadraticMap.map_add Q,hr,he,zero_add,add_zero]⟩

theorem square_root [Finite F] (hc : (2 : F) = 0) (a : F) : ∃ b : F, b^2 = a := by
  apply Finite.surjective_of_injective (f := fun b : F => b^2) _ a
  intro x y he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  exact h.trans (neg_eq_of_add_eq_zero_left (by rw [← two_mul,hc,zero_mul]))

theorem adjust [Finite F] (hc : (2 : F) = 0) (hv : Q u ≠ 0)
    (hr : ∀ v, polar Q u v = 0) (x : V) (a : F) :
    ∃ b : F, Q (b • u + x) = a := by
  obtain ⟨b,hb⟩ := square_root hc ((a - Q x) / Q u)
  refine ⟨b,?_⟩
  rw [QuadraticMap.map_add Q,polar_smul_left,hr,smul_zero,add_zero,
    QuadraticMap.map_smul,smul_eq_mul,← pow_two,hb,div_mul_cancel₀ _ hv,sub_add_cancel]

variable [Finite F] [Finite V]

theorem odd_of_vector (hQ : Q.radical = ⊥) (hc : (2 : F) = 0) (hu : u ≠ 0)
    (hr : ∀ v, polar Q u v = 0) : Odd (finrank F V) := by
  induction hd : finrank F V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    by_cases h : Submodule.span F {u} = ⊤
    · have he := finrank_span_singleton (K := F) hu
      rw [h,finrank_top,hd] at he
      exact ⟨0,by omega⟩
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
    obtain ⟨b,hb⟩ := adjust hc (value_ne_zero hQ hu hr) hr x 0
    have hn : b • u + x ≠ 0 := by
      intro he
      exact hx (Submodule.mem_span_singleton.mpr ⟨-b,by
        rw [neg_smul,neg_eq_of_add_eq_zero_right he]⟩)
    obtain ⟨P⟩ := plane_of_isotropic hQ hn hb
    have hm : u ∈ P.rest := (P.mem_rest _).mpr
      ⟨by rw [polar_comm,hr],by rw [polar_comm,hr]⟩
    let w : P.rest := ⟨u,hm⟩
    have hw : w ≠ 0 := fun he => hu (congrArg Subtype.val he)
    have hw' : ∀ v, polar P.tail w v = 0 := fun v => hr v.val
    have hp := P.dimension
    obtain ⟨k,hk⟩ := ih (finrank F P.rest) (by omega) (P.radical hQ) hw hw' rfl
    exact ⟨k+1,by omega⟩

theorem singular (hQ : Q.radical = ⊥) (hd : ¬ Q.polarBilin.Nondegenerate) :
    (2 : F) = 0 ∧ Odd (finrank F V) := by
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have hk : Q.polarBilin.ker ≠ ⊥ := fun h =>
    hd (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr h)
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hr (v : V) : polar Q u v = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
  have hc := hr u
  rw [polar_self,nsmul_eq_mul,Nat.cast_ofNat] at hc
  have h := (mul_eq_zero.mp hc).resolve_right (value_ne_zero hQ hn hr)
  exact ⟨h,odd_of_vector hQ h hn hr⟩

end GI.Height.OuterBudget.Quad.OddSpace
