module

public import GITheory.Auxiliary.Radical.Lifts
public import GITheory.Auxiliary.Residue.Diagonal

@[expose] public section

/-!
# All matched residue units have lifts over the identity

Use unit lifting onto the image algebra. Neither the coefficient
algebra nor its image needs to be semisimple for this argument.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

open GI.Auxiliary.Projection

def pairUnit (t : L.matchedˣ) : (M × M)ˣ := Units.map L.matched.val.toMonoidHom t

def projected (t : L.matchedˣ) := Units.map L.proj.toMonoidHom t

variable [Finite M]

def motionOf (t : L.matchedˣ) : L.motions :=
  ⟨(Diagonal.first (L.pairUnit t),Diagonal.second (L.pairUnit t)),
    Normalizes.member t.val.property.1,Normalizes.member t.val.property.2.1,t.val.property.2.2⟩

theorem internal_motion (t : L.matchedˣ) : L.internal (L.motionOf t) :=
  ⟨t.val.property.1,t.val.property.2.1⟩

theorem residue_motion (t : L.matchedˣ) : L.image (L.motionOf t) = L.projected t :=
  Units.ext rfl

theorem matched_onto (c : (W M)ˣ) (hc : c.val ∈ L.base) :
    ∃ t : L.matchedˣ, L.projected t = c := by
  have : Finite (W M) := Finite.of_surjective _ (bar_surjective (F := F))
  obtain ⟨a,he⟩ := units_surjective F L.read.toRingHom L.onto (restrictUnit L.base c hc)
  exact ⟨a,Units.ext (congrArg Subtype.val he)⟩

theorem liftable (c : (W M)ˣ) (hc : c.val ∈ L.base) :
    ∃ g, L.internal g ∧ L.image g = c := by
  obtain ⟨a,rfl⟩ := L.matched_onto c hc
  exact ⟨_,L.internal_motion a,L.residue_motion a⟩

omit [Finite M] in
theorem member {g : L.motions} (hg : L.internal g) : (L.image g).val ∈ L.base :=
  ⟨L.coeff g hg,rfl⟩

end Layer

end GI.Auxiliary.Radical
