module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Disjoint
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Letters

@[expose] public section

/-!
# Permutations on the disjoint local domain

The low-level wreath writer works with the inverse permutation. At
each source position we supply its destination under the right action
and the alphabet permutation attached to its loop.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source) (a : u.Orbit)

abbrev localDegree := u.w.orbitWidth u.s.gamma a
abbrev perm := u.w.orbitPerm u.s.gamma a
abbrev chart := u.w.orbitAut u.s.gamma a

theorem chart_perm (g : u.stab a) :
    Wreath.disjoint (u.rank a) (u.letterPerm a) (u.chart a g) = u.perm a g := rfl

theorem back (g : u.stab a) (j : u.Position a) :
    (u.chart a g).outer⁻¹ j = u.target a j g :=
  (u.action a).inv_toPerm_apply g j

theorem original_rank (j : u.Position a) : u.original a (u.rank a j) = u.row a j := by
  rw [original,Equiv.symm_apply_apply]

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include hw ha

theorem degree : Num Γ (fun i => (u i).localDegree (a i)) :=
  (h.width a ha).mul (h.letters hw a ha)

set_option maxHeartbeats 800000 in
theorem perm (g : ∀ i, (u i).stab (a i))
    (hg : Scan.Table Γ (fun i => (u i).embed (a i) (g i))) :
    Scan.Table Γ (fun i => (u i).perm (a i) (g i)) := by
  refine Word.congr (disjointWord (Γ := Γ) (I := fun i => (u i).Position (a i))
    (G := fun i => MulAut ((u i).w.Reference (u i).s.gamma (a i)))
    (m := fun i => (u i).width (a i)) (n := fun i => (u i).w.orbitSize (u i).s.gamma (a i))
    (fun i => (u i).rank (a i))
    (fun i => (u i).letterPerm (a i))
    (fun i => (u i).chart (a i) (g i)) (h.width a ha) (h.letters hw a ha) ?_)
    (fun i => congrArg (Codec.permutation _).put ((u i).chart_perm (a i) (g i)))
  intro β Δ e r he j hj
  have h' := h.pull e r he
  let b := fun t => a (e t)
  have hb := ha.pull e r he
  let y := fun t => g (e t)
  have hy := hg.pull e r he
  have hs : Num Δ (fun t => ((u (e t)).row (b t) (j t)).val) := by
    apply (h'.original b hb (fun t => (u (e t)).rank (b t) (j t)) hj).congr
    exact fun t => congrArg Fin.val ((u (e t)).original_rank (b t) (j t))
  refine ⟨?_,h'.baseAction (hw.pull e r he) b hb j hs y hy⟩
  apply (h'.move b hb j hs y hy).congr
  intro t
  exact congrArg (fun z => ((u (e t)).rank (b t) z).val)
    ((u (e t)).back (b t) (y t) (j t)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
