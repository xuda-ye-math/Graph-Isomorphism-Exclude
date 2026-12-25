module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Packing

@[expose] public section

/-!
# A single supported row in the chart

For a letter in the kernel of the top action, the synchronized
element supported at row i is the identity at all other rows.
The chart computation still visits each destination in order.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source)

abbrev Fiber := listGroup u.s.gamma
abbrev inclusion := (Jobs.cover u.N).comp u.Fiber.subtype

variable (i j : u.Orbit) (g : u.Fiber)

theorem single_letter :
    (if j.val = i.val then u.inclusion g else 1) =
      Jobs.cover u.N (u.quotientRows.atRow (u.quotientRows.single i g) j) := by
  change _ = Jobs.cover u.N (((Pi.mulSingle i g : u.Orbit → u.Fiber) j).val)
  by_cases e : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,ite_eq_left rfl]
    rfl
  rw [Pi.mulSingle_eq_of_ne e,Subgroup.coe_one,map_one,ite_eq_right (mt Fin.ext e)]

theorem single_top :
    u.projected.action (u.quotientRows.outer (u.quotientRows.single i g)) = 1 :=
  map_one u.projected.action

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem single (i : ∀ a, (u a).Orbit) (hi : Num Γ (fun a => (i a).val))
    (g : ∀ a, (u a).Fiber) (hg : Scan.Table Γ (fun a => (u a).inclusion (g a))) :
    Scan.Table Γ (fun a => (u a).fullChart ((u a).quotientRows.single (i a) (g a))) := by
  let n := fun a => (u a).L.count
  apply h.fullChart hw (fun a => (u a).quotientRows.single (i a) (g a))
  · exact Word.congr (Scan.Table.identity h.basic.degree) fun a =>
      congrArg (Codec.permutation _).put ((u a).single_top (i a) (g a)).symm
  apply Word.congr (Word.iteEq (Num.finIndex Γ n) (hi.liftFin n)
    (hg.liftFin n) (Scan.Table.identity (h.seed.degree.liftFin n)))
  intro k
  have e := (u k.1).single_letter (i k.1) k.2 (g k.1)
  dsimp only
  rw [← e]
  split <;> rfl

theorem single_list (i : ∀ a, (u a).Orbit) (hi : Num Γ (fun a => (i a).val))
    (l : ∀ a, List (u a).Fiber) (hl : PermList Γ (fun a => (l a).map (u a).inclusion)) :
    PermList Γ (fun a =>
      ((l a).map ((u a).quotientRows.single (i a))).map (u a).fullChart) := by
  let k := fun a => (l a).length
  have n := Atom.Probe.count (l := l) (f := fun a => (u a).inclusion) hl
  have gs := Atom.Probe.entries (l := l) (f := fun a => (u a).inclusion) hl h.seed.degree
  have out := (h.liftFin k).single (hw.liftFin k) (fun j => i j.1) (hi.liftFin k)
    (fun j => (l j.1).get j.2) gs
  apply Word.congr (Atom.Probe.mapTables (l := l)
    (fun a g => (u a).fullChart ((u a).quotientRows.single (i a) g)) n out)
  intro a
  dsimp only
  erw [List.map_map]
  rfl

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

