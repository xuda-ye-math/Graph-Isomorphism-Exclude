module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Upper
public import GIMachine.First.Affine.Transversal.Conjugation
public import GIMachine.First.Joint.Lift.Generators

@[expose] public section

/-!
# A lower chief interval in the physical recursion

The upper endpoint lies in the radical. The pulled-back factor
is therefore abelian. Its list of representatives has exactly
the width of the original step, irrespective of the size of the
projection kernel.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.ChiefStep

variable {r : Rates} {a : ℕ}

structure Stage (r : Rates) (a : ℕ) extends Board r a where
  B : Node z.y.x
  U : Node z.y.x
  chief : ChiefStep B.group U.group
  below : U.group ≤ z.y.z.base.group

namespace Stage

variable (x : Stage r a)

abbrev A := x.z.D.factor (x.B.factor x.U x.chief)
abbrev q := x.B.width x.U
abbrev L := x.A.lifts x.z.S
abbrev layer := x.A.orbits x.τ
abbrev m := x.layer.count
abbrev bot := x.B.group.comap x.z.D.project
abbrev top := x.U.group.comap x.z.D.project

theorem solvable : Group.IsSolvable x.U.group := by
  let _ := x.z.y.z.solvable
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective x.below)

theorem abelian : IsMulCommutative (sectionGroup x.bot x.top) :=
  (Pull.abelian x.z.D.project x.z.D.onto).mpr (x.B.chief_abelian x.U x.chief x.solvable)

theorem count : x.L.reps.length = x.q := by
  rw [L,Fixed.Factor.count,Pull.order x.z.D.project x.z.D.onto]
  exact (x.B.width_exact x.U x.chief.strict.le).symm

theorem size : x.q ≤ x.z.y.x.b ^ 14 :=
  (x.B.width_le_card x.U x.chief.strict.le).trans
    ((Subgroup.card_le_of_le x.below).trans (x.z.y.z.toState.small x.z.y.F x.z.y.abelian))

theorem two : 2 ≤ x.q := x.B.two_le_width x.U x.chief.strict

def job : Affine.Transversal.Job where
  G := x.z.G
  H := x.z.H
  d := x.z.y.d
  s := x.z.s
  n := x.n
  R := x.z.R
  S := x.z.S
  B := x.bot
  U := x.top
  A := x.A
  ρ := x.τ
  c := x.c
  bound := x.z.y.x.b ^ 14
  cap := x.count.le.trans x.size

end Stage

variable {α β : Type} {Γ : Context α} {x : α → Stage r a}

structure StageView (Γ : Context α) (x : α → Stage r a) : Prop
    extends Seen Γ (fun i => (x i).toBoard) where
  low : PermList Γ (fun i => Affine.visible (x i).B)
  high : PermList Γ (fun i => Affine.visible (x i).U)

theorem StageView.weaken (h : StageView Γ x) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : StageView Δ (x ∘ e) :=
  ⟨h.toSeen.weaken inc,Word.pull h.low e inc.port inc.value,Word.pull h.high e inc.port inc.value⟩


end GI.Quartic.TableRAM.Primitive.Abelian

