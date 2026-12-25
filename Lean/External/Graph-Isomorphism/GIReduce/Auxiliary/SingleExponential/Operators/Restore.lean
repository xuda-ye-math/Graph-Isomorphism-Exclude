module

public import GIReduce.Auxiliary.SingleExponential.Projection.Pull
public import GIReduce.Auxiliary.SingleExponential.Components.Nonfull
public import GIReduce.Auxiliary.SingleExponential.Operators.Masks

@[expose] public section

/-!
# Expanding a projected coset in the current subgroup

Retain the projected generators, adjoin the generators on the omitted
letters, and use the identity extension of the representative. This
recovers the entire preimage, including for an empty reply.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open Recursion GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {s : ℕ}
    (p : Parts G s I) (d : Finset I)

open GI.FiniteAlgebra.Transport GI.Auxiliary.Normalization

variable (l : List G) (hl : listGroup l = ⊤)

def expand (a : Option (GeneratorCoset (p.block d))) : Option (GeneratorCoset G) :=
  a.map fun z => ⟨p.expand d l z.generators,z.rep.val⟩

include hl in
theorem expand_exact (a : Option (GeneratorCoset (p.block d))) :
    answers (expand p d l a) = p.mask d ⁻¹' answers a := by
  cases a with
  | none => rfl
  | some z =>
    change RightSet (listGroup (p.expand d l z.generators)) z.rep.val =
      p.mask d ⁻¹' RightSet (listGroup z.generators) z.rep
    ext g
    rw [mem_rightSet,Set.mem_preimage,mem_rightSet,p.expanded d hl]
    change p.mask d (g*z.rep.val⁻¹) ∈ listGroup z.generators ↔ _
    rw [map_mul,map_inv,p.fixed]

variable {S T : Set G} {U : Set (p.block d)} (e : T = p.mask d ⁻¹' U)
    (proper : T ≠ Set.univ) (keeps : S ⊆ T)

include e proper in
theorem child_proper : U ≠ Set.univ := by
  rintro rfl
  exact proper e

def restore (a : Output U) : Components.Nonfull S where
  answer := expand p d l a.answer
  contains := keeps.trans (show T ⊆ _ by rw [expand_exact p d l hl,a.exact,e])
  proper := by rw [expand_exact p d l hl,a.exact,← e]; exact proper

end GI.Auxiliary.SingleExponential.Operators
