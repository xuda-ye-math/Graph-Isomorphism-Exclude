module

public import Isomorphism.LogSquared.ModelRAM.Scalars
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Array

@[expose] public section

/-! # Uniform rows of varying length over any encoded alphabet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)

def packRow {X : Type} {m : ℕ} (f : X → Bits) (v : Fin m → X) :=
  Replay.receipts ((List.ofFn (fun j => f (v j))).map id)

variable {X : α → Type} {m : α → ℕ} {f : ∀ i, X i → Bits} {v : ∀ i, Fin (m i) → X i}

theorem write_row (hm : Num Γ m)
    (h : Word (Γ.bindFin m) (fun z => f z.1 (v z.1 z.2))) :
    Word Γ (fun i => packRow (f i) (v i)) :=
  Archive.array (f := id) (xs := fun i j => f i (v i j)) hm h

theorem read_row (h : Word Γ (fun i => packRow (f i) (v i)))
    (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f i (v i (j i))) :=
  Archive.Records.index (f := id) (xs := fun i k => f i (v i k)) h j hj

theorem tuple_rows {l : ∀ i, List (X i)}
    (w : Archive.Visible Γ f l) (hm : Num Γ m)
    (hp : Num Γ (fun i => (l i).length ^ m i)) (h : ∀ i, 0 < (l i).length) :
    Archive.Visible Γ (fun i => packRow (f i)) (fun i => tuples (l i) (m i)) := by
  let n := fun i => (tuples (l i) (m i)).length
  let r := fun z : Σ i, Fin (n i) => m z.1
  apply Archive.visible (hp.congr fun _ => (tuples_size ..).symm)
  apply write_row (hm.liftFin n)
  exact tuple_entry ((w.liftFin n).liftFin r) ((hm.liftFin n).liftFin r)
    ((hp.liftFin n).liftFin r) (fun z => h z.1.1) (fun z => z.1.2)
    ((Num.finIndex Γ n).liftFin r) Sigma.snd (Num.finIndex _ r)

end GI.LogSquared.Wide.Wire.ModelPlay
end
