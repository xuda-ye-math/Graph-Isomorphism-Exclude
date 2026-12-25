module

public import GIMachine.Auxiliary.SingleExponential.Central.Native
public import GIMachine.Auxiliary.SingleExponential.Central.Problem
public import GITheory.Auxiliary.SingleExponential.Central.Inverse

@[expose] public section

/-!
# An arbitrary projective matrix input

Choose a native pivot to fix the representative at each permutation
label. Its matrix lift is a section of the scalar extension. The
reciprocal of the kernel scalar is the character to be realized.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

structure Input where
  K : Ground
  x : Native K
  positive : 0 < x.m
  v : Atom.View
  ρ : ProjectiveRight K.F v.G x.V
  one : ∀ t, ρ.act 1 t = t

namespace Input

open Central.Matrices

variable (q : Input)

abbrev first := q.x.zero q.positive

instance active : Nontrivial q.x.V :=
  ⟨⟨q.x.basis q.first,0,q.x.basis.ne_zero q.first⟩⟩

instance finite : Finite q.v.G := Finite.of_injective _ q.v.faithful

abbrev choice : Model.Choice q.ρ := Central.choice q.x.basis q.first q.ρ q.one

abbrev evaluation : Evaluate.Model where
  v := q.v
  tag g := q.x.op (q.choice.matrix g)
  cap := (q.x.liftSpace q.positive).opCap
  bound _ := (q.x.liftSpace q.positive).op_length _

abbrev E := group q.ρ q.one
abbrev D := extension q.ρ q.one
abbrev matrix := Central.Matrices.matrix q.ρ q.one

def sectionAt (g : q.v.G) : q.E := ⟨(g,q.choice.matrix g),q.choice.valid g⟩

theorem label_section (g : q.v.G) : q.D.p (q.sectionAt g) = g := rfl

theorem section_one : q.sectionAt 1 = 1 :=
  Subtype.ext (Prod.ext rfl q.choice.one)

end Input

end GI.RAM.Auxiliary.SingleExponential.Lifts
