module

public import Isomorphism.LogSquared.CoreRAM.Alphabet
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Control

@[expose] public section

/-!
# The row action is already present in the packet

For a chart with distinct rows, its slot labels are exactly the
one-based entries of the row permutation. Thus the entire generator
column is already in permutation-list format. Transfer along the
faithful cover then computes the row action for arbitrary elements.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central


namespace Layer

variable (x : Layer)

abbrev rowMap := x.motion.rows.comp x.X.C.top

theorem row_apply (g : x.X.H) (i : x.X.I) :
    x.rowMap g (x.num i) = x.num (x.perm g i) :=
  x.valid.motion_rows x.accepted x.common x.linked x.onto g i _
    (x.valid.slot_action x.common x.linked g i)

theorem row_order : x.X.C.rows.map x.num = List.finRange x.size := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,x.count]
  intro i hi hj
  rw [List.getElem_map,List.getElem_finRange]
  apply Fin.ext
  dsimp only [num]
  rw [x.X.C.rowNumber_get x.nodup]
  exact List.get_idxOf x.nodup ⟨i,by simpa using hi⟩

theorem shifts_eq (g : x.X.H) :
    x.X.shifts g = (List.finRange x.size).map fun a => (x.rowMap g a).val + 1 := by
  rw [← x.row_order,List.map_map]
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_apply]
  rw [x.row_apply,x.valid.slot_action x.common x.linked]
  exact x.code _

theorem encoded (g : x.X.H) :
    Codec.nat.list.put (x.X.shifts g) = (Codec.permutation x.size).put (x.rowMap g) := by
  rw [x.shifts_eq,permutation_put,entries,List.ofFn_eq_map]
  change Codec.nat.put (List.map _ _).length ++ List.flatMap _ (List.map _ _) = _
  rw [List.length_map,List.length_finRange,List.flatMap_map,List.flatMap_map]
  rfl

theorem encoded_list :
    Codec.nat.list.list.put x.X.actions =
      (Codec.permutation x.size).list.put (x.X.B.map x.rowMap) := by
  change Codec.nat.put (x.X.B.map x.X.shifts).length ++
      (x.X.B.map x.X.shifts).flatMap Codec.nat.list.put =
    Codec.nat.put (x.X.B.map x.rowMap).length ++
      (x.X.B.map x.rowMap).flatMap (Codec.permutation x.size).put
  rw [List.length_map,List.length_map,List.flatMap_map,List.flatMap_map]
  exact congrArg (fun f => Codec.nat.put x.X.B.length ++ x.X.B.flatMap f) (funext x.encoded)

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h


theorem rows (l : ∀ i, List (x i).X.H)
    (hl : PermList Γ (fun i => (l i).map (x i).X.cover)) :
    PermList Γ (fun i => (l i).map (x i).rowMap) :=
  Atom.Lift.transfer (fun i => (x i).X.cover) (fun i => (x i).rowMap)
    (fun i => (x i).X.C.view.faithful) (fun i => (x i).X.B) l (fun i => (x i).gen)
    h.data.degree h.size h.data.columns.full
    (Word.congr h.data.columns.actions (fun i => (x i).encoded_list)) hl

theorem row (g : ∀ i, (x i).X.H)
    (hg : Scan.Table Γ (fun i => (x i).X.cover (g i))) :
    Scan.Table Γ (fun i => (x i).rowMap (g i)) := by
  have ht := h.rows (fun i => [g i]) ((PermList.empty _).cons hg)
  exact ht.get h.size (i := fun _ => ⟨0,by simp⟩) (Num.const Γ 0)

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

