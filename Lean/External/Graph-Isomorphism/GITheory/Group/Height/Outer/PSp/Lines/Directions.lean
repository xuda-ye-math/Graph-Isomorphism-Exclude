module

public import GITheory.Group.Height.Outer.PSp.Lines.Centralizer

@[expose] public section

/-!
# Automorphisms of the projective transvection geometry

An automorphism taking transvections to transvections induces a map
of directions preserving orthogonality in both directions. The same
direction works simultaneously for every coefficient on a line.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T] {ℓ : E →ₗ[F] F}

theorem directions (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ)) (e : MulAut T)
    (he : ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
      e (q (scaled ℓ v c)) = q (scaled ℓ w d)) :
    ∃ f : E × E → E × E, f 0 = 0 ∧ (∀ x, x ≠ 0 → f x ≠ 0) ∧
      (∀ x y, pair ℓ (f x) (f y) = 0 ↔ pair ℓ x y = 0) ∧
      ∀ v c, ∃ b, e (q (scaled ℓ v c)) = q (scaled ℓ (f v) b) := by
  have hr (v : E × E) : ∃ (w : E × E) (a : F), (w = 0 ↔ v = 0) ∧ a ≠ 0 ∧
      e (q (scaled ℓ v 1)) = q (scaled ℓ w a) := by
    by_cases hv : v = 0
    · subst v
      exact ⟨0,1,Iff.rfl,one_ne_zero,by rw [scaled_zero_vector,map_one,map_one]⟩
    obtain ⟨w,a,ha⟩ := he v 1
    have hn : q (scaled ℓ w a) ≠ 1 := by
      rw [← ha]
      exact (map_ne_one_iff e e.injective).mpr (project_ne_one hℓ q hk hv one_ne_zero)
    have hw : w ≠ 0 := by
      rintro rfl
      exact hn (by rw [scaled_zero_vector,map_one])
    exact ⟨w,a,iff_of_false hw hv,fun h => hn (by rw [h,scaled_zero,map_one]),ha⟩
  choose f a hf ha hh using hr
  refine ⟨f,(hf 0).mpr rfl,fun x => mt (hf x).mp,?_,?_⟩
  · intro x y
    rw [← commute_iff hℓ q hk (ha x) (ha y),← hh,← hh,commute_map_iff,
      commute_iff hℓ q hk one_ne_zero one_ne_zero]
  intro v c
  by_cases hv : v = 0
  · subst v
    exact ⟨0,by rw [scaled_zero_vector,scaled_zero,map_one,map_one]⟩
  obtain ⟨u,d,hd⟩ := he v c
  exact image_line hℓ q hq hk e hv (mt (hf v).mp hv) (ha v) (hh v) hd

end GI.Height.OuterBudget.Symp
