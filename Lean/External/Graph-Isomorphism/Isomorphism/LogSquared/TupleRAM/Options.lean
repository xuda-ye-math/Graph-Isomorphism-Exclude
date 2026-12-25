module

public import Isomorphism.LogSquared.TupleRAM.Outcome
public import Isomorphism.LogSquared.ModelRAM.Enumeration
public import Isomorphism.LogSquared.ModelRAM.Rows
public import Isomorphism.LogSquared.ModelRAM.Find

@[expose] public section

/-! # All trial tuples in the exact order used by the refinement -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic
open ModelPlay Star.Residual
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)

variable {X : α → Type} {l : ∀ i, List (X i)} {f : ∀ i, X i → Bits} {m : α → ℕ}

def pack {Y : Type} (g : Y → Bits) (xs : List Y) := Replay.receipts ((xs.map g).map id)

theorem expand {Y : Type} (u : List Y) (k : ℕ) :
    options u k = (List.range (k+1)).flatMap (fun j => (tuples u j).map List.ofFn) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [options]
    conv => rhs; rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [ih]

theorem option_rows (w : Archive.Visible Γ f l) (hm : Num Γ m)
    (hp : Num Γ (fun i => (l i).length ^ m i)) (h : ∀ i, 0 < (l i).length) :
    Archive.Visible Γ (fun i => pack (f i)) (fun i => options (l i) (m i)) := by
  let n := fun i => m i + 1
  let k := fun z : Σ i, Fin (n i) => z.2.val
  have nk := Num.finIndex Γ n
  have b : Num (Γ.bindFin n) (fun z => (l z.1).length ^ k z) :=
    Radix.bounded (hp.liftFin n) (Binary.pow (Binary.ofNum (w.count.liftFin n)) nk)
      fun z => Nat.pow_le_pow_right (h z.1) (Nat.le_of_lt_succ z.2.isLt)
  have r := tuple_rows (w.liftFin n) nk b (fun z => h z.1)
  simp only [expand]
  apply collect (hm.add (Num.const Γ 1)) (fun i j => (tuples (l i) j).map List.ofFn)
  apply Archive.map (fun z => tuples (l z.1) (k z)) (fun _ => List.ofFn) r.count
  apply r.entries.congr
  intro z
  simp only [k,pack,packRow,List.map_ofFn,Function.comp_def]

end GI.LogSquared.Wide.Wire.TuplePlay
end
