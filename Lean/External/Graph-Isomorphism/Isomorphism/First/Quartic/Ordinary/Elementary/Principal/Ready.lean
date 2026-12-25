module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Row

@[expose] public section

/-!
# Detecting failed rows before restoring the omitted column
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

variable (s : Source) (w : s.Grid) (b : s.Label)

abbrev Blank := ∀ i, w i b = none
abbrev Ready := Sparse.ready s.roster s.base b w = true

theorem ready_iff (hb : s.Blank w b) :
    s.Ready w b ↔ ∀ j : s.Index,
      ¬(s.roster.get j ≠ s.base ∧ s.pick (w (s.roster.get j)) = none) := by
  rw [Ready,Sparse.ready,List.all_eq_true]
  constructor
  · rintro h j ⟨hne,he⟩
    have hs := h _ ((List.mem_erase_of_ne hne).mpr (List.get_mem _ _))
    rw [Padded.pick_erase _ _ (hb _)] at hs
    exact (Option.isSome_iff_ne_none.mp hs) he
  · intro h i hi
    have hn := ((s.task.typeList_nodup s.x.F).mem_erase_iff.mp hi).1
    have hn' := h (s.number i)
    rw [s.at_number] at hn'
    rw [Padded.pick_erase _ _ (hb i)]
    exact Option.isSome_iff_ne_none.mpr fun he => hn' ⟨hn,he⟩

end Source

theorem Origin.pad_blank (z : Origin) (d : Delivery z.toSource) (b : z.Label) :
    z.Blank (z.pad d b) b := by
  intro i
  simp [pad,Padded.frame]

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h

set_option maxHeartbeats 550000 in
theorem ready (b : ∀ i, (u i).Label) (hb : ∀ i, (u i).Blank (w i) (b i)) :
    Num Γ (fun i => bit ((u i).Ready (w i) (b i))) := by
  let n := fun i => (u i).roster.length
  let j := fun z : Σ i, Fin (n i) => (u z.1).roster.get z.2
  have h' := h.liftFin n
  have hj := h'.fields.index j (h'.fields.projection Sigma.snd (Num.finIndex Γ n))
  have eq := labelEqBit (Γ := Γ.bindFin n) (u := fun z => u z.1) j (fun z => (u z.1).base)
    hj (h'.fields.index _ h'.fields.anchor)
  apply (noneFin (n := n) (p := fun i k => (u i).roster.get k ≠ (u i).base ∧
    (u i).pick (w i ((u i).roster.get k)) = none) h.fields.count
    (bit_and (bit_not eq) (h'.row j hj).empty)).congr
  exact fun i => congrArg bit (propext ((u i).ready_iff (w i) (b i) (hb i)).symm)

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
