module

public import GITheory.Auxiliary.SingleExponential.Refinement.Tracking
public import GITheory.Auxiliary.Radical.System

@[expose] public section

/-!
# Original residues and the first comparison

Only the right residue of an exact pair is needed for a strict cut.
The same unit is the left residue times the original target. This
supplies the two initial translations of the first comparison.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Refinement

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Components

variable {F G M : Type*} [Field F] [Group G] [Ring M] [Algebra F M] [Finite M]
    (E B : Family F G M) (u : Mˣ)

def original : Set (W M)ˣ := {z | ∃ (a : G) (p b : Mˣ),
  E.allows a p ∧ B.allows a b ∧ p = b*u ∧ Units.map (bar F).toMonoidHom p = z}

def first [Finite (W M)] :
    Tracking (E.map (bar F)) (B.map (bar F)) 1 (bar F u.val) (original E B u) where
  right := ⟨Reader.direct _,1⟩
  left := ⟨Reader.direct _,Units.map (bar F).toMonoidHom u⟩
  covers := by
    rintro _ ⟨a,p,b,hp,hb,eq,rfl⟩
    let π := Units.map (bar (M := M) F).toMonoidHom
    have he : π p = π b * π u := by rw [eq,map_mul]
    have h : Pass (E.map (bar F)) (B.map (bar F)) 1 (bar F u.val) a (π p) (π b) :=
      ⟨E.preserves _ hp,B.preserves _ hb,(one_mul _).trans (congrArg Units.val he)⟩
    refine ⟨_,_,_,h,?_,?_⟩
    · apply Units.ext
      exact mul_one _
    · exact Units.ext (congrArg Units.val he.symm)

end GI.Auxiliary.SingleExponential.Refinement
