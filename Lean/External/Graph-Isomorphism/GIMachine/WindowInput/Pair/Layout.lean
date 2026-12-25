module

public import GIMachine.WindowInput.Pair.Grid
public import GIMachine.Window.Table
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Coordinate order for square tables and marks

The product numbering sends a pair to the second coordinate plus the
degree times the first. The two countdown loops agree with this order.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ}

theorem grid_flat (f : Fin (n*n) → Bits) :
    gridBits (fun i j : Fin n => f (finProdFinEquiv (i,j))) = (List.ofFn f).flatten := by
  rw [List.ofFn_mul',List.flatten_flatten,List.map_ofFn,gridBits]
  congr 2
  funext i
  unfold Function.comp
  congr 2
  funext j
  apply congrArg f
  apply Fin.ext
  exact Nat.add_comm _ _

def pairedTable (p q : Table n) : Table (n*n) :=
  finProdFinEquiv.permCongr (Equiv.prodCongr p q)

theorem pairedTable_apply (p q : Table n) (i j : Fin n) :
    pairedTable p q (finProdFinEquiv (i,j)) = finProdFinEquiv (p i,q j) := by
  rw [pairedTable,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

def coordinate (p q : Table n) (i j : Fin n) :=
  Codec.nat.put ((q j).val + n*(p i).val + 1)

theorem coordinate_grid (p q : Table n) :
    gridBits (coordinate p q) = entries (pairedTable p q) := by
  let f := fun z => (Codec.label (n*n)).put (pairedTable p q z)
  have hf : coordinate p q = fun i j => f (finProdFinEquiv (i,j)) := by
    funext i j
    rw [show f (finProdFinEquiv (i,j)) =
      (Codec.label (n*n)).put (finProdFinEquiv (p i,q j)) by simp [f,pairedTable_apply]]
    rfl
  rw [hf,grid_flat,entries, List.flatMap_def,List.map_ofFn]
  rfl

def marked (i j : Fin n) := [decide (i=j)]

theorem marked_grid (f : Fin (n*n) → Bool)
    (hf : ∀ i j : Fin n, f (finProdFinEquiv (i,j)) = decide (i=j)) :
    gridBits (@marked n) = List.ofFn f := by
  have he : @marked n = fun i j => [f (finProdFinEquiv (i,j))] := by
    funext i j
    rw [hf]
    rfl
  rw [he,grid_flat (fun k => [f k])]
  rw [show (fun k => [f k]) = (fun x => [x]) ∘ f from rfl,← List.map_ofFn]
  have hx (l : Bits) : (l.map fun x => [x]).flatten = l := by
    induction l with
    | nil => rfl
    | cons b bs ih => rw [List.map_cons,List.flatten_cons,ih,List.singleton_append]
  exact hx _

end GI.RAM.WindowInput.Pair
