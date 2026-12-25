module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Gamma
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Center
public import GIReduce.Abelian.Types.Ordinary.Stamped

@[expose] public section

/-!
# The ordered projectors of an active leaf

A row number addresses the same primitive projector as in the sparse
controller. No enumeration of the module or of the center is required.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic

namespace Source

variable (s : Source)

abbrev Label := s.task.Label s.x.F
abbrev roster : List s.Label := s.task.typeList s.x.F
abbrev Index := Fin s.roster.length
abbrev number := GI.Vector.Affine.Frame.Types.number s.N s.gamma s.task.leaf.simple
  s.task.leaf.positive

def projection (b : s.Label) := Elimination.row s.N.coords.endomorphisms.tests b.val.val

theorem available : 0 < s.roster.length :=
  GI.Vector.Affine.Frame.Types.count_pos s.N s.gamma s.task.leaf.simple s.task.leaf.positive

theorem at_number (b : s.Label) : s.roster.get (s.number b) = b :=
  s.number.symm_apply_apply b

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem roster :
    Word Γ (fun i => Elimination.rows (u i).N.coords.endomorphisms.tests
      ((u i).roster.map fun b => b.val.val)) :=
  h.leaf.typeRoster (fun i => (u i).view) (fun i => (u i).gamma) h.gamma
    (fun i => (u i).task.leaf.simple) (fun i => (u i).task.leaf.positive)

theorem count : Num Γ (fun i => (u i).roster.length) :=
  (Elimination.count h.roster).congr (fun _ => List.length_map _)

theorem projection (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (u i).projection ((u i).roster.get (j i))) := by
  let k := fun i => (j i).cast
    (List.length_map (as := (u i).roster) (fun b : (u i).Label => b.val.val)).symm
  apply (Elimination.row_at (i := k) h.leaf.endWidth h.roster hj).congr
  intro i
  simp only [Source.projection, List.get_eq_getElem,List.getElem_map,k,Fin.val_cast]

theorem label (b : ∀ i, (u i).Label) (hb : Num Γ (fun i => ((u i).number (b i)).val)) :
    Word Γ (fun i => (u i).projection (b i)) :=
  (h.projection (fun i => (u i).number (b i)) hb).congr fun i => by
    rw [(u i).at_number]

theorem anchor :
    Word Γ (fun i => (u i).projection ((u i).task.principalAnchor (u i).x.F)) :=
  h.projection (fun i => ⟨0,(u i).available⟩) (Num.const Γ 0)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
