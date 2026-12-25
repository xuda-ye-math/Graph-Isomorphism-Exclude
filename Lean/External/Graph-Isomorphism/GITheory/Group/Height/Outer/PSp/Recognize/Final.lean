module

public import GITheory.Group.Height.Outer.PSp.Recognize.Conjugate
public import GITheory.Group.Height.Outer.PSp.Geometry.SmallLift
public import GITheory.Group.Height.Outer.PSp.Lines.Projective
public import GITheory.Group.Height.Outer.PSp.Quotient.TwoClasses

@[expose] public section

/-!
# Recognition of projective symplectic transvections

Every automorphism preserves the transvections except possibly in
dimension four over a field of characteristic two. In this exception
all transvections lie in a single class and there is only one possible
other image class. Their stabilizer has index at most two.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

variable {T : Type*} [Group T] [Finite F] [Finite E] [Module.Finite F E]

namespace Recognize

private theorem all_squares (h : (2:F) = 0) (c : F) : ∃ d : F, d^2 = c := by
  have hi : Function.Injective (fun d : F => d^2) := by
    intro a b he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
    · exact h'
    have hneg : -b = b := neg_eq_of_add_eq_zero_left (by rw [← two_mul,h,zero_mul])
    exact h'.trans hneg
  exact Finite.surjective_of_injective hi c

variable (p : Sp ℓ →* T)

omit [Finite E] [Module.Finite F E] in
theorem same_class (h : (2:F) = 0) (v : E × E) (c : F) (hn : p (scaled ℓ v c) ≠ 1) :
    IsConj (p (scaled ℓ (1,0) 1)) (p (scaled ℓ v c)) := by
  obtain ⟨d,rfl⟩ := all_squares h c
  have he : scaled ℓ (d • v) 1 = scaled ℓ v (d^2) := by rw [scaled_smul,one_mul]
  have hv : d • v ≠ 0 := fun e => hn (by rw [← he,e,scaled_zero_vector,map_one])
  obtain ⟨k,hk⟩ := move_nonzero ℓ (u := (1,0)) (by simp) hv
  apply p.map_isConj
  exact isConj_iff.mpr ⟨k,by rw [scaled_conjugate,hk,he]⟩

omit [Finite F] [Finite E] [Module.Finite F E] in
theorem projected (hp : Function.Surjective p) {t : T}
    (h : IsConj (p (scaled ℓ (1,0) 1)) t) :
    ∃ w d, t = p (scaled ℓ w d) := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  obtain ⟨k,rfl⟩ := hp a
  exact ⟨k.val (1,0),1,by rw [← scaled_conjugate,map_mul,map_mul,map_inv]⟩

theorem image (hℓ : ℓ 1 = 1) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (Sp ℓ)) (a : MulAut T) (v : E × E) (c : F) :
    (∃ w d, a (p (scaled ℓ v c)) = p (scaled ℓ w d)) ∨
      (2:F) = 0 ∧ Module.finrank F E = 2 ∧
        ∃ g : Sp ℓ, p g = a (p (scaled ℓ v c)) ∧ Special g := by
  by_cases hn : p (scaled ℓ v c) = 1
  · exact Or.inl ⟨v,0,by rw [hn,map_one,scaled_zero,map_one]⟩
  let _ : Finite (Sp ℓ) := Finite.of_injective (fun g : Sp ℓ => g.val.toFun)
    (fun _ _ he => Symplectic.ext (congrFun he))
  obtain ⟨g,he,hg,hp',hc⟩ := small_lift hℓ p hp hk a v c hn
  rcases small_class hℓ hg hp' hc with ⟨w,d,rfl⟩|⟨h,hf,hs⟩
  · exact Or.inl ⟨w,d,he.symm⟩
  exact Or.inr ⟨h,hf,g,he,hs⟩

end Recognize

open Recognize

theorem recognize (hℓ : ℓ 1 = 1) (p : Sp ℓ →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (Sp ℓ)) :
    ∃ U : Subgroup (MulAut T), U.index ≤ 2 ∧
      ∀ a ∈ U, ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
        a (p (scaled ℓ v c)) = p (scaled ℓ w d) := by
  by_cases hex : (2:F) = 0 ∧ Module.finrank F E = 2
  · let x := p (scaled ℓ (1,0) 1)
    have other (a : MulAut T) (ha : ¬ IsConj x (a x)) :
        ∃ g : Sp ℓ, p g = a x ∧ Special g := by
      rcases image p hℓ hp hk a (1,0) 1 with ⟨w,d,he⟩|⟨_,_,hs⟩
      · change a x = _ at he
        have hn : p (scaled ℓ w d) ≠ 1 := by
          intro h
          have hx := a.map_eq_one_iff.mp (he.trans h)
          exact ha (by rw [hx,map_one])
        exact (ha (he.symm ▸ same_class p hex.1 w d hn)).elim
      exact hs
    obtain ⟨U,hu,hU⟩ := two_classes x (by
      intro a b ha hb
      obtain ⟨g,hg,hs⟩ := other a ha
      obtain ⟨k,hk',ht⟩ := other b hb
      rw [← hg,← hk']
      exact p.map_isConj (hs.conjugate hℓ ht))
    refine ⟨U,hu,fun a ha v c => ?_⟩
    by_cases hn : p (scaled ℓ v c) = 1
    · exact ⟨v,0,by rw [hn,map_one,scaled_zero,map_one]⟩
    exact projected p hp ((hU a ha).trans (a.toMonoidHom.map_isConj (same_class p hex.1 v c hn)))
  refine ⟨⊤,by simp,fun a _ v c => ?_⟩
  exact (image p hℓ hp hk a v c).resolve_right (fun h => hex ⟨h.1,h.2.1⟩)

end GI.Height.OuterBudget.Symp
