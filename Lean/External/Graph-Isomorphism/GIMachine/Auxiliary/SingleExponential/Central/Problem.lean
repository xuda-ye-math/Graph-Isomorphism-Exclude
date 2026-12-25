module

public import GIMachine.Auxiliary.SingleExponential.Central.Space
public import GIMachine.Quartic.Solvable.Evaluate.Sift

@[expose] public section

/-!
# A displayed action admitting a signed section

The faithful labels specify a permutation view. All scalar information
is carried by the displayed matrices, whose representations may be over
arbitrary extension fields.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

section

variable {G : Type} [Group G] [DecidableEq G] {n : ℕ}
    (u : G →* Perm n) (hu : Function.Injective u)

def view : Atom.View where
  G := G
  X := Fin n
  D := {
    ρ := RightAction.ofPerm u
    faithful := by rw [RightAction.toPerm_ofPerm]; exact hu
    points := List.finRange n
    covers := fun _ => List.mem_finRange _
    nodup := List.nodup_finRange _ }
  n := n
  e := Equiv.refl _
  order := List.map_id _

theorem view_act : (view u hu).act = u := by
  change (Equiv.refl (Fin n)).permCongrHom.toMonoidHom.comp
    (RightAction.ofPerm u).toPerm = _
  rw [RightAction.toPerm_ofPerm]
  ext g i
  rfl

end

structure Problem where
  s : Space
  v : Atom.View
  ρ : ProjectiveRight s.F v.G s.V
  one : ∀ x, ρ.act 1 x = x
  [finite : Finite v.G]
  hs : Forest.Series v.G

namespace Problem

attribute [instance] finite

variable (P : Problem)

open Central.Matrices

def signed : Model.Signed P.ρ := Central.Matrices.signed P.ρ P.one P.s.b P.s.first P.hs

abbrev model : Evaluate.Model where
  v := P.v
  tag g := P.s.op (P.signed.matrix g)
  cap := P.s.opCap
  bound _ := P.s.op_length _

end Problem

end GI.RAM.Auxiliary.SingleExponential.Lifts
