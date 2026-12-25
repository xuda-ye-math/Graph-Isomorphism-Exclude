module

public import GIMachine.Window.Compact.Membership

@[expose] public section

/-!
# Prefix stabilizers by the identity-base Sims table

Filtering the final entries by level selects the pointwise stabilizer
of an initial interval. The output list is the literal filtered list,
including its order and any redundant generators.
-/

noncomputable section
namespace GI.RAM.FrameTable.Kernel

open GraphIso GraphIso.Sims Window.Compact

variable {N : ℕ} (m : ℕ) (gs : List (Window.Table N))

def selected := entriesFrom m (build N (List.range N).toArray (rows gs)).2.1

def «prefix» := (selected m gs).map (PermData.denote N)

theorem base_eq (n : ℕ) : frontBase n (emptyWin n) = (List.range n).toArray := by
  have h (i : ℕ) : getB (Array.replicate n false) i = false := by
    simp only [getB,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
    split <;> rfl
  simp [frontBase,emptyWin,h]

theorem table_eq :
    selected m gs = entriesFrom m (tableFor N (emptyWin N) (rows gs)).2.1 := by
  rw [selected,tableFor,base_eq]

theorem selected_valid : GensData.AllValid N (selected m gs) := by
  rw [table_eq]
  exact entriesFrom_valid (emptyWin_valid N) (rows_valid gs) m

theorem rows_prefix :
    rows («prefix» m gs) = entriesFrom m
      (build N (List.range N).toArray (rows gs)).2.1 := by
  change rows («prefix» m gs) = selected m gs
  rw [rows,«prefix»,List.map_map]
  exact List.map_congr_left (g := id) (fun _ h =>
    (PermData.eq_ofPerm_denote (selected_valid m gs _ h)).symm) |>.trans (List.map_id _)

theorem prefix_length : («prefix» m gs).length ≤ N*N := by
  rw [«prefix»,List.length_map,table_eq]
  exact length_entriesFrom_le (emptyWin_valid N) (rows_valid gs) m

theorem prefix_group (hm : m ≤ N) (p : Window.Table N) :
    p ∈ listGroup («prefix» m gs) ↔ p ∈ listGroup gs ∧
      ∀ i : Fin N, i.val < m → p i = i := by
  rw [← rows_group («prefix» m gs),rows_prefix,← base_eq,← rows_group gs]
  change p ∈ GensData.denote N (entriesFrom m (tableFor N (emptyWin N) (rows gs)).2.1) ↔ _
  rw [mem_denote_entriesFrom (emptyWin_valid N) (rows_valid gs),base_eq]
  refine and_congr_right fun _ => ?_
  have hv (i : ℕ) (hi : i < m) : get (List.range N).toArray i = i := by
    rw [get_toArray,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
      (by rw [List.length_range]; omega),Option.getD_some,List.getElem_range]
  constructor
  · intro h i hi
    have ht := h i.val hi
    rw [hv _ hi,act_of_lt _ i.isLt] at ht
    exact Fin.ext ht
  · intro h i hi
    rw [hv _ hi,act_of_lt _ (by omega)]
    exact congrArg Fin.val (h ⟨i,by omega⟩ hi)

end GI.RAM.FrameTable.Kernel
