module

public import GITheory.Group.Height.Outer.Geck.Lift.Matrix
public import GITheory.Group.Height.Outer.Geck.Weyl.Projection

@[expose] public section

/-!
# Integral compatibility of the simple root formulas

All coefficients in a divided-power string are integers. The positive
and negative words therefore specialize together with their inverses.
Each monomial representative admits a lift with the same Weyl action.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}

namespace Specialization

variable [Fintype ι] [P.IsReduced] (i : b.support)

theorem compatible_positive {a : K} {x : k} (ha : s.rel a x) :
    s.Compatible (positive i a) (positive i x) := by
  intro u v h l
  change s.rel (step i a u l) (step i x v l)
  cases l with
  | inl j =>
    by_cases he : j = i
    · subst j
      simpa only [step,ite_true] using
        s.add (h (.inl i)) (s.mul ha (h (.inr (P.reflectionPerm i i))))
    simpa only [step,he,ite_false] using h (.inl j)
  | inr j =>
    by_cases he : j = i.val
    · subst j
      have ht : s.rel (total i u) (total i v) :=
        s.sum _ (fun l => s.mul (s.int _) (h (.inl l)))
      simp only [step,ite_true]
      exact s.add (s.add (h _) (s.mul ha ht)) (s.mul (s.pow ha 2) (h _))
    simp only [step,he,ite_false,translate]
    exact s.add (s.add (s.add (h _) (s.mul ha (s.mul (s.nat _) (h _))))
      (s.mul (s.pow ha 2) (s.mul (s.nat _) (h _))))
      (s.mul (s.pow ha 3) (s.mul (s.nat _) (h _)))

theorem positive_inv (z : K) : (positive i z)⁻¹ = positive i (-z) := by
  rw [inv_eq_iff_mul_eq_one,← positive_add,add_neg_cancel,positive_zero]

omit [Fintype ι] [P.IsReduced] in
theorem flip_inv (b : P.Base) (K : Type*) [Field K] : (flip b K)⁻¹ = flip b K := by
  rw [inv_eq_iff_mul_eq_one]
  exact LinearEquiv.ext (fun x => flip_twice x)

theorem paired_positive {a : K} {x : k} (ha : s.rel a x) :
    s.Paired (positive i a) (positive i x) := by
  exact ⟨compatible_positive i ha,by rw [positive_inv,positive_inv]; exact compatible_positive i (s.neg ha)⟩

omit [Fintype ι] [P.IsReduced] in
theorem paired_flip (s : Specialization K k) (b : P.Base) :
    s.Paired (flip b K) (flip b k) := by
  have h : s.Compatible (flip b K) (flip b k) := by
    intro u v hu l
    cases l with
    | inl j => exact hu (.inl j)
    | inr j => exact hu (.inr (P.reflectionPerm j j))
  exact ⟨h,by rw [flip_inv,flip_inv]; exact h⟩

theorem paired_negative {a : K} {x : k} (ha : s.rel a x) :
    s.Paired (negative i a) (negative i x) :=
  ((s.paired_flip b).mul (paired_positive i ha)).mul (s.paired_flip b)

theorem paired_weyl {a : Kˣ} {x : kˣ} (ha : s.rel a.val x.val) :
    s.Paired (weyl i a) (weyl i x) :=
  ((paired_positive i ha).mul (paired_negative i (s.neg (s.inv ha x.ne_zero)))).mul
    (paired_positive i ha)

theorem paired_torus {a : Kˣ} {x : kˣ} (ha : s.rel a.val x.val) :
    s.Paired (torus i a) (torus i x) :=
  (paired_weyl i ha).mul (paired_weyl i (s.neg s.one))

theorem lift_monomial (s : Specialization K k) (h : monomial b k) :
    ∃ g : monomial b K, s.Paired g.val h.val ∧ weylHom b K g = weylHom b k h := by
  have hx : ∃ g : monomial b K, s.Paired g.val h.val := by
    refine monomial_induction (p := fun a => ∃ g : monomial b K, s.Paired g.val a)
      ?_ ?_ ⟨1,s.paired_one⟩ ?_ ?_ h.property
    · intro j c
      obtain ⟨a,ha⟩ := s.onto c.val
      let d := Units.mk0 a (s.ne ha c.ne_zero)
      exact ⟨⟨_,torus_mem_monomial j d⟩,paired_torus j ha⟩
    · intro j
      exact ⟨⟨_,weyl_one_mem_monomial j⟩,paired_weyl j s.one⟩
    · rintro _ _ ⟨g,hg⟩ ⟨u,hu⟩
      exact ⟨g*u,hg.mul hu⟩
    rintro _ ⟨g,hg⟩
    exact ⟨g⁻¹,hg.inv⟩
  obtain ⟨g,hg⟩ := hx
  refine ⟨g,hg,Moves.unique (g := h.val) ?_ (moves_of_mem h)⟩
  exact fun i j he => moves_of_mem g i j (s.ne (hg.entry i j) he)

end Specialization
end GI.Geck.Bruhat
