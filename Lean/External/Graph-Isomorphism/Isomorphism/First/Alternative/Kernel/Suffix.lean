module

public import GIMachine.First.Prefix.Model
public import GraphIso.Reductions.BlockAction

@[expose] public section

/-!
# Recovering the original permutation from a prefix stabilizer

The first m points carry the block names. The remaining n entries
carry the original permutation shifted by m. Reading those entries
and subtracting m recovers it in the original order.
-/

namespace GI.RAM.FrameTable.Kernel

open GraphIso

variable (m n : ℕ)

def pad : Window.Table n →* Window.Table (m+n) where
  toFun g := extendPerm 1 g
  map_one' := extendPerm_one
  map_mul' g h := by
    simpa only [one_mul] using extendPerm_mul (1 : Window.Table m) 1 g h

def cut (p : Window.Table (m+n)) (i : Fin n) : Fin n :=
  ⟨(p (Fin.natAdd m i)).val - m,by have hi := i.isLt; have hp := (p (Fin.natAdd m i)).isLt; omega⟩

def suffix (p : Window.Table (m+n)) : Window.Table n :=
  if h : (∀ i, cut m n p⁻¹ (cut m n p i) = i) ∧
      (∀ i, cut m n p (cut m n p⁻¹ i) = i) then
    ⟨cut m n p,cut m n p⁻¹,h.1,h.2⟩
  else 1

theorem cut_pad (g : Window.Table n) (i : Fin n) :
    cut m n (pad m n g) i = g i := by
  apply Fin.ext
  change (extendFun (1 : Window.Table m) g (Fin.natAdd m i)).val - m = _
  rw [extendFun_natAdd,Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem suffix_pad (g : Window.Table n) :
    suffix m n (pad m n g) = g := by
  have hl (i : Fin n) : cut m n (pad m n g)⁻¹ (cut m n (pad m n g) i) = i := by
    rw [← map_inv,cut_pad,cut_pad]
    exact g.symm_apply_apply i
  have hr (i : Fin n) : cut m n (pad m n g) (cut m n (pad m n g)⁻¹ i) = i := by
    rw [← map_inv,cut_pad,cut_pad]
    exact g.apply_symm_apply i
  rw [suffix,dite_eq_left ⟨hl,hr⟩]
  exact Equiv.ext (cut_pad m n g)

theorem pad_injective : Function.Injective (pad m n) :=
  Function.LeftInverse.injective (suffix_pad m n)

theorem unpad (gs : List (Window.Table (m+n))) (G : Subgroup (Window.Table n))
    (h : listGroup gs = G.map (pad m n)) :
    listGroup (gs.map (suffix m n)) = G := by
  have he : (gs.map (suffix m n)).map (pad m n) = gs := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro p hp
    have hp' : p ∈ G.map (pad m n) := h ▸ (show p ∈ listGroup gs from Subgroup.subset_closure hp)
    obtain ⟨g,_,rfl⟩ := hp'
    rw [Function.comp_apply,suffix_pad]
    rfl
  apply Subgroup.map_injective (pad_injective m n)
  rw [← listGroup_map,he,h]

end GI.RAM.FrameTable.Kernel
