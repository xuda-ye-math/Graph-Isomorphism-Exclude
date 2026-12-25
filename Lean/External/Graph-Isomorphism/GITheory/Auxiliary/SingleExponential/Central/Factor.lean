module

public import GITheory.Auxiliary.SingleExponential.Central.Uniform
public import GITheory.Auxiliary.SingleExponential.Central.Presentation
public import GITheory.Auxiliary.SingleExponential.Central.Twist
public import GITheory.Auxiliary.SingleExponential.Central.Extension

@[expose] public section

/-!
# A prescribed character on the alternating factor

The scalar defect of the normalized lifts gives one field element.
In the group of pairs modulo prescribed scalars, matching that element
on the matrix side gives the untwisted alternating presentation.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup Subgroup

variable {F G E : Type} [Field F] [Group G] [Group E]

variable {X : Type} [Fintype X] [LinearOrder X] {a b : X}

structure Factor (D : Extension F E G) (f : alternatingGroup X →* G) (hab : a ≠ b) where
  x : Point a b → E
  normal : Normalized D.p f hab x
  defect : D.p.ker
  square : defect ^ 2 = 1
  pair : ∀ i j, i ≠ j → (x i * x j)^2 = defect.val

namespace Factor

theorem exists_of_large (D : Extension F E G) (f : alternatingGroup X →* G) (hab : a ≠ b)
    (hx : 9 ≤ Nat.card X) : Nonempty (Factor D f hab) := by
  obtain ⟨x,h⟩ := normalized D.p D.onto D.central f hab hx
  obtain ⟨d,_⟩ := Spare.fresh hab hx [] (by simp)
  refine ⟨x,h,⟨(x d.left*x d.right)^2,MonoidHom.mem_ker.mpr (h.pair_image _ _ d.ne)⟩,
    Subtype.ext (h.pair D.onto D.central hx _ _ d.ne),?_⟩
  exact fun _ _ e => h.common D.onto D.central hx _ _ _ _ e d.ne

variable {D : Extension F E G} {f : alternatingGroup X →* G} {hab : a ≠ b}
    (B : Factor D f hab)

def sign := D.χ B.defect

theorem sign_square : B.sign ^ 2 = 1 := by rw [sign,← map_pow,B.square,map_one]

theorem realize {I : Type} [Fintype I] [DecidableEq I] (y : Point a b → GL I F)
    (cube : ∀ i, y i ^ 3 = 1)
    (pair : ∀ i j, i ≠ j → (y i * y j)^2 = scalar I B.sign) :
    ∃ s : alternatingGroup X →* D.Class I, (D.down I).comp s = f ∧
      ∀ i, s (cycle hab i) = D.pair (B.x i) (y i) := by
  let z := fun i => D.pair (B.x i) (y i)
  have hz : Relations z := by
    constructor
    · intro i
      rw [show z i = _ from rfl,Extension.pair_pow,B.normal.power,cube,D.pair_one]
    · intro i j h
      unfold z
      rw [Extension.pair_mul,Extension.pair_pow,B.pair i j h,pair i j h]
      exact D.diagonal_one B.defect
  obtain ⟨s,hs⟩ := presentation hab z hz
  refine ⟨s,hom_ext hab (fun i => ?_),hs⟩
  rw [MonoidHom.comp_apply,hs]
  exact B.normal.image i

variable [DecidableEq F]

abbrev matrix := Clifford.lift hab B.sign B.sign_square

theorem alternating :
    ∃ s : alternatingGroup X →* D.Class (Clifford.Bits X),
      (D.down _).comp s = f ∧ ∀ i, s (cycle hab i) = D.pair (B.x i) (B.matrix i) :=
  B.realize B.matrix (Clifford.lift_cube hab _ B.sign_square)
    (Clifford.lift_pair hab _ B.sign_square)

end Factor

end GI.Auxiliary.SingleExponential.Central
