module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Owner
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Batch

@[expose] public section

/-!
# Diagonal and single-slot members of the synchronized group
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Source

variable (s : Source)

abbrev kernel := s.task.Γ s.x.F
abbrev together := s.quotient.together s.N.action
abbrev single := s.quotient.single s.N.action

end Source

namespace Numbering

theorem single_table {G T : Type} [Group G] [DecidableEq T] {H : Subgroup G}
    {n m : ℕ} (φ : G →* Perm n) (e : T ≃ Fin m) (a : T) (g : H) (j : Fin m) :
    (if j.val = (e a).val then (Codec.permutation _).put (φ g.val)
      else (Codec.permutation n).put 1) =
    (Codec.permutation _).put (φ (Pi.mulSingle (M := fun _ : T => H) a g (e.symm j)).val) := by
  by_cases h : j.val = (e a).val
  · rw [ite_eq_left h,Fin.ext h,e.symm_apply_apply,Pi.mulSingle_eq_same]
  have hj : e.symm j ≠ a := by
    intro he
    exact h (congrArg Fin.val ((e.apply_symm_apply j).symm.trans (congrArg e he)))
  rw [ite_eq_right h,Pi.mulSingle_eq_of_ne hj,Subgroup.coe_one,map_one]

end Numbering

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem together (g : ∀ i, (u i).N.G)
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Signal Γ u (fun i => (u i).together (g i)) := by
  refine ⟨h,?_⟩
  apply Atom.Probe.mapTables (l := fun i => (u i).roster)
    (fun i a => Jobs.cover (u i).N ((u i).row ((u i).together (g i)) a)) h.count
  apply Word.congr (hg.liftFin (fun i => (u i).roster.length))
  intro w
  rfl

theorem single (a : ∀ i, (u i).Label) (ha : Num Γ (fun i => ((u i).number (a i)).val))
    (g : ∀ i, (u i).kernel)
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i).val)) :
    Signal Γ u (fun i => (u i).single (a i) (g i)) := by
  refine ⟨h,?_⟩
  let k := fun i => (u i).roster.length
  apply Atom.Probe.mapTables (l := fun i => (u i).roster)
    (fun i b => Jobs.cover (u i).N ((u i).row ((u i).single (a i) (g i)) b)) h.count
  apply (Word.iteEq (Num.finIndex Γ k) (ha.liftFin k)
    (hg.liftFin k) (Scan.Table.identity (h.leaf.degree.liftFin k))).congr
  intro w
  have he := Numbering.single_table (H := (u w.1).kernel)
    (Jobs.cover (u w.1).N) (u w.1).number (a w.1) (g w.1) w.2
  exact he.trans rfl

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
