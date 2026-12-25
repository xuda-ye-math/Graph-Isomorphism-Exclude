module

public import GITheory.Auxiliary.SingleExponential.Central.LinearOrbit
public import GITheory.Auxiliary.SingleExponential.Central.Encoding
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Linear orbit equations on vector spaces

The original summand sits in the enlarged space by extending its
coordinates by zero. The matrix criterion gives an exact encoding
for this particular inclusion.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Slices
open scoped Kronecker Matrix

variable {G X I : Type} [Group G] [Fintype X] [DecidableEq X] {π : G →* Perm X}
    {F P D T : Type} [Field F] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

namespace Coupling

variable {R : Marking π I} (C : Coupling R F D T)
variable [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

open Module Encoding

abbrev W (I P D F : Type) := Main I P D → F
abbrev U (R : Marking π I) (P D T F : Type) := Total R P D T → F

def embed (R : Marking π I) (F P D T : Type) [Field F] :
    W I P D F →ₗ[F] U R P D T F where
  toFun x := Sum.elim x 0
  map_add' _ _ := funext fun i => by cases i <;> simp
  map_smul' _ _ := funext fun i => by cases i <;> simp

def columns (P : Type) [Fintype P] [DecidableEq P] (l : Tests X) :=
  (C.op P l).toLinearMapRight'

def permit (g : G) (S : End F (W I P D F)) : Prop :=
  ∃ L : I → Matrix P P F, S = (moving (R.ρ.actEquiv g) (C.front g L)).toLinearMapRight'

theorem intertwines (g : G) (A : Matrix (Total R P D T) (Total R P D T) F) :
    Intertwines (tests π) (C.columns P) g A.toLinearMapRight' ↔ C.Works g A := by
  constructor
  · intro h l
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul,Matrix.toLinearMapRight'_mul]
    exact LinearMap.ext (h l)
  intro h l u
  change A.toLinearMapRight' ((C.op P l).toLinearMapRight' u) =
    (C.op P _).toLinearMapRight' (A.toLinearMapRight' u)
  rw [← Matrix.toLinearMapRight'_mul_apply,h l,Matrix.toLinearMapRight'_mul_apply]

theorem insertion (g : G) (L : I → Matrix P P F) :
    Over (embed R F P D T) ((C.extension g L).toBlocks₁₁.toLinearMapRight')
      (C.extension g L).toLinearMapRight' := by
  intro x
  rw [Matrix.toLinearMapRight'_apply,Matrix.toLinearMapRight'_apply,original]
  change Sum.elim x (0 : Extra R P D T → F) ᵥ* Matrix.fromBlocks
    (moving (R.ρ.actEquiv g) (C.front g L)) 0 0
      (moving (R.pairs.actEquiv g) (C.back g L)) = _
  rw [Matrix.vecMul_fromBlocks]
  simp [embed,Function.comp_def,show (fun _ : Extra R P D T => (0 : F)) = 0 from rfl]

variable [Nonempty D] [Nonempty T]

theorem describe (g : G) (V : End F (U R P D T F)) :
    Intertwines (tests π) (C.columns P) g V ↔
      ∃ L : I → Matrix P P F, V = (C.extension g L).toLinearMapRight' := by
  obtain ⟨A,rfl⟩ := Matrix.toLinearMapRight'.surjective V
  rw [C.intertwines,C.solutions]
  simp only [Matrix.toLinearMapRight'.injective.eq_iff]

theorem encoding : Exact (tests π) (C.columns P) (embed R F P D T) C.permit := by
  have hi : Function.Injective (embed R F P D T) :=
    fun _ _ h => funext fun i => congrFun h (.inl i)
  refine ⟨hi,?_,?_,?_⟩
  · intro g V h
    obtain ⟨L,rfl⟩ := (C.describe _ _).mp h
    exact ⟨_,⟨L,rfl⟩,C.insertion g L⟩
  · rintro g S ⟨L,rfl⟩
    exact ⟨_,(C.intertwines _ _).mpr (C.valid g L),C.insertion g L⟩
  intro g S V V' hv hv' he he'
  obtain ⟨L,rfl⟩ := (C.describe _ _).mp hv
  obtain ⟨L',rfl⟩ := (C.describe _ _).mp hv'
  have h : L = L' := by
    apply C.unique g
    apply Matrix.toLinearMapRight'.injective
    apply LinearMap.ext
    intro w
    apply hi
    rw [← C.insertion,← C.insertion,he,he']
  rw [h]

end Coupling
end GI.Auxiliary.SingleExponential.Central
