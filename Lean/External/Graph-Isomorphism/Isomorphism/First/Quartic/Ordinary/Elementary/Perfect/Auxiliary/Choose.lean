module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Kernel

@[expose] public section

/-!
# Reading the synchronized solution at a given top

The local lift and kernel at a row depend on one actual entry of
the restored grid. Its second coordinate is the inverse image of
the row under the displayed permutation for the top.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Types
open Rows.Panel (atIndex index_value)

namespace Source

variable (u : Source)

abbrev rowMatrix := matrix (Jobs.cover u.N) u.pair.1
abbrev topAnswer := Solvable.reply u.projected.action u.pair.2
abbrev choose (q : u.Top) := u.quotientRows.choose u.recovery u.pair.1 q
abbrev locals (q : u.Top) (a : u.Orbit) := u.quotientRows.localList u.recovery u.pair.1 q a
abbrev kernels (q : u.Top) := u.quotientRows.kernels u.recovery u.pair.1 (List.finRange _) q

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (M : Word Γ (fun i => (u i).rowMatrix))
    (q : ∀ i, (u i).Top)
    (hq : Scan.Table Γ (fun i => (u i).projected.action (q i)))

include M hq

theorem chosen_entry (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val)) :
    Word Γ (fun i => Solvable.reply (Jobs.cover (u i).N)
      ((u i).quotientRows.entry (u i).pair.1 (q i) (a i))) := by
  apply matrix_cell (fun i => Jobs.cover (u i).N) (fun i => (u i).pair.1)
    h.seed.degree h.count M a _ ha
  exact (((h.actionColumn.element q hq).inv h.count).apply (j := a) ha).congr
    (fun i => congrArg Fin.val (RightAction.inv_toPerm_apply _ _ _))

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem choose : Scan.Table Γ (fun i => (u i).fullChart ((u i).choose (q i))) := by
  let n := fun i => (u i).L.count
  have he := (h.liftFin n).chosen_entry (M.liftFin n) (fun j => q j.1) (hq.liftFin n)
    Sigma.snd (Num.finIndex Γ n)
  exact h.fullChart hw (fun i => (u i).choose (q i)) hq
    ((h.liftFin n).selectTop (fun j => q j.1) (hq.liftFin n) _ he)

theorem kernels :
    PermList Γ (fun i => ((u i).kernels (q i)).map (u i).fullChart) := by
  let n := fun i => (u i).L.count
  let k := fun i => (List.finRange (n i)).length
  have he := (h.liftFin k).chosen_entry (M.liftFin k) (fun j => q j.1) (hq.liftFin k)
    (fun j => atIndex j.2) (index_value n)
  exact h.insertAll hw (fun i => (u i).locals (q i)) ((h.liftFin k).local_kernel _ he)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
