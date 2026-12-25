module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Positions

@[expose] public section

/-!
# Tabulating a top followed by equal-width rows

The physical numbering is the top segment followed by the rows in
order, each with its full local width. Splitting the output list
avoids any division at zero width or zero row count.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Segments

theorem product {α : Type} {n w : ℕ} (f : Fin (n*w) → α) :
    List.ofFn f = (List.ofFn fun i : Fin n =>
      List.ofFn fun j : Fin w => f (finProdFinEquiv (i,j))).flatten := by
  rw [List.ofFn_mul]
  congr 2
  funext i
  congr 2
  funext j
  apply congrArg f
  apply Fin.ext
  exact (congrArg (· + j.val) (Nat.mul_comm _ _)).trans (Nat.add_comm _ _)

variable {α : Type} {Γ : Formula.Context α} {m n w : α → ℕ}

abbrev cell (m : ℕ) {n w : ℕ} (i : Fin n) (j : Fin w) :=
  Fin.natAdd m (finProdFinEquiv (i,j))

theorem tabulate (f : ∀ a, Fin (m a + n a * w a) → Bits)
    (hm : Num Γ m) (hn : Num Γ n) (hw : Num Γ w)
    (ht : Word (Γ.bindFin m) (fun z => f z.1 (Fin.castAdd _ z.2)))
    (hl : Word ((Γ.bindFin n).bindFin (fun z => w z.1))
      (fun z => f z.1.1 (cell _ z.1.2 z.2))) :
    Word Γ (fun a => (List.ofFn (f a)).flatten) := by
  have t := Word.tabulateFin hm (f := fun a i => f a (Fin.castAdd _ i)) ht
  have l := Word.tabulateFin (hw.liftFin n) (f := fun z j => f z.1 (cell _ z.2 j)) hl
  have r := Word.tabulateFin hn (f := fun a i =>
    (List.ofFn fun j : Fin (w a) => f a (cell _ i j)).flatten) l
  apply (t.append r).congr
  intro a
  rw [List.ofFn_add,List.flatten_append,product,List.flatten_flatten,List.map_ofFn]
  rfl

theorem table (p : ∀ a, Perm (m a + n a * w a))
    (hm : Num Γ m) (hn : Num Γ n) (hw : Num Γ w)
    (ht : Num (Γ.bindFin m) (fun z => (p z.1 (Fin.castAdd _ z.2)).val))
    (hl : Num ((Γ.bindFin n).bindFin (fun z => w z.1))
      (fun z => (p z.1.1 (cell _ z.1.2 z.2)).val)) :
    Scan.Table Γ p := by
  have entries := tabulate (fun a j => Codec.nat.put ((p a j).val+1)) hm hn hw
    (ht.add (Num.const _ 1)).put (hl.add (Num.const _ 1)).put
  apply ((hm.add (hn.mul hw)).put.append entries).congr
  intro a
  rw [permutation_put,GI.RAM.entries,List.flatMap_def,List.map_ofFn]
  rfl

end Segments

end GI.Quartic.Large.Linear.Jobs.AttachRAM
