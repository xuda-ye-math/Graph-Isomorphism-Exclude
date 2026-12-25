module

public import Isomorphism.LogSquared.RelativeRAM.Series.External

@[expose] public section

/-! # Replaying diagonal constraints at the top subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

variable {x : α → Fiber} {n : α → ℕ}
    (ρ : ∀ i, RightAction (x i).H (Fin (n i))) (M : ∀ i, Cells (x i).H (n i))
    (raw : Word Γ (fun i => (packet (x i).D.base (ρ i) (M i)).encode))
include raw

theorem original : Arena Γ x := by
  let t := fun i => packet (x i).D.base (ρ i) (M i)
  have hs := Restrict.degree_num (t := t) raw
  have hn := Restrict.rows_num (t := t) raw
  refine ⟨hs,?_⟩
  apply Word.congr (First.Direct.Extension.left hs hn (Restrict.columns_word (t := t) raw))
  intro i
  change (Codec.permutation (x i).s).list.put
    ((GI.Graph.FirstPlans.Frame.Layers.columns (x i).D.base (ρ i)).map Prod.fst) = _
  rw [Graph.FirstPlans.Frame.Layers.columns,List.map_map]
  rfl

omit raw in
theorem diagonal_get {m : ℕ} {H : Type} (c : Cells H m) (j : Fin (diagonalCells c).length)
    (e : (diagonalCells c).length = m) :
    (diagonalCells c).get j = c (Fin.cast e j) (Fin.cast e j) := by
  obtain ⟨j,hj⟩ := j
  unfold diagonalCells at *
  change ((List.finRange m).map fun i => c i i)[j]'hj = _
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem terminal (env : Coordinates Γ x) (live : Physical Γ (fun i => (x i).X)) :
    Plays Γ (fun i => Stack.script (outside ((x i).X.log
      (VisibleTable.terminal (x i).D (x i).h (x i).fee (x i).hi (M i)))))
      (fun i => (x i).result (VisibleTable.terminal (x i).D (x i).h (x i).fee (x i).hi (M i))) := by
  let t := fun i => packet (x i).D.base (ρ i) (M i)
  have hn : Num Γ n := Restrict.rows_num (t := t) raw
  have eq (i : α) : (diagonalCells (M i)).length = n i := by
    rw [diagonalCells,List.length_map,List.length_finRange]
  apply tag
  apply impose (original ρ M raw) (env.meets live) (fun i => diagonalCells (M i))
    (hn.congr fun i => (eq i).symm)
  intro β Δ e inc j hj
  let a := fun i => Fin.cast (eq (e i)) (j i)
  apply Word.congr (Restrict.select_word (t := fun i => t (e i)) (raw.weaken inc)
    (u := a) (v := a) hj hj)
  intro i
  have he : (diagonalCells (M (e i))).get (j i) = M (e i) (a i) (a i) := by
    exact diagonal_get _ _ _
  exact congrArg (x (e i)).reply he.symm

end GI.LogSquared.Wide.Wire.RelativeCascade
end
