module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Lines

@[expose] public section

/-!
# A permuted line basis supplies its quotient charts

Projection onto one coefficient is surjective, and all coefficients
separate the original vector. A group element moves the chosen
coefficient by the same scalar as the associated basis vector.
-/

noncomputable section

namespace GI.Vector.Coordinates.LineBasis

open Module GI.FiniteAlgebra

variable {F G U : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : ProjectiveRight F G U} (A : LineBasis ρ)

abbrev pieces : Pieces F U where
  I := A.I
  W _ := F
  q := A.b.coord
  onto i c := ⟨c • A.b i,by simp [Basis.coord_apply]⟩
  joint := by
    intro x y h
    apply A.b.repr.injective
    ext i
    exact congrFun h i

theorem transport (i : A.I) (g : G) :
    ∃ c : Fˣ, ∀ v, A.b.coord (A.labels.act i g) (ρ.act g v) = (c : F) • A.b.coord i v := by
  classical
  obtain ⟨a,ha⟩ := A.moves_label i g
  refine ⟨a,?_⟩
  have e : (A.b.coord (A.labels.act i g)).comp (ρ.act g).toLinearMap =
      (a : F) • A.b.coord i := by
    apply A.b.ext
    intro j
    by_cases h : j = i
    · subst j
      simp [ha,Basis.coord_apply]
    · obtain ⟨b,hb⟩ := A.moves_label j g
      have ne : A.labels.act j g ≠ A.labels.act i g := by
        intro eq
        have r := congrArg (fun x => A.labels.act x g⁻¹) eq
        rw [← A.labels.act_mul,← A.labels.act_mul,mul_inv_cancel,A.labels.act_one,
          A.labels.act_one] at r
        exact h r
      simp [hb,Basis.coord_apply,ne,h]
  exact fun v => LinearMap.congr_fun e v

theorem carry (i : A.I) (g : G) (v : U) (h : A.pieces.q i v = 0) :
    A.pieces.q (A.labels.act i g) (ρ.act g v) = 0 := by
  obtain ⟨a,ha⟩ := A.transport i g
  exact (ha v).trans (by rw [show A.b.coord i v = 0 from h,smul_zero])

theorem count : Fintype.card A.pieces.I = finrank F U :=
  (finrank_eq_card_basis A.b).symm

end GI.Vector.Coordinates.LineBasis
