module

public import Isomorphism.LogSquared.TupleRAM.Options
public import Isomorphism.LogSquared.ModelRAM.Product

@[expose] public section

/-! # A word for each simultaneous column and row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual Matrix
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
variable {u : α → Format} {m : α → ℕ} {z : ∀ i, PairSpace (u i).K (m i)}

def both (b : Format) {k : ℕ} (x : PairSpace b.K k) :=
  Replay.receipts ([packRow b.pack x.1, packRow b.pack x.2].map id)

theorem make_pair (h : Line Γ u m (fun i => (z i).1)) (g : Line Γ u m (fun i => (z i).2)) :
    Word Γ (fun i => both (u i) (z i)) :=
  (Archive.single (f := id) (x := fun i => packRow (u i).pack (z i).1) h).append
    (Archive.single (f := id) (x := fun i => packRow (u i).pack (z i).2) g)

theorem read_pair (h : Word Γ (fun i => both (u i) (z i))) :
    Line Γ u m (fun i => (z i).1) ∧ Line Γ u m (fun i => (z i).2) := by
  let x := fun i => packRow (u i).pack (z i).1
  let y := fun i => packRow (u i).pack (z i).2
  have w : Archive.Records Γ id (fun i => [x i,y i]) := h
  exact ⟨w.read (Num.const _ 0) x (fun i => [y i]) (fun _ => rfl),
    w.read (Num.const _ 1) y (fun _ => []) (fun _ => rfl)⟩

theorem duplicate {Y : α → Type} {l : ∀ i, List (Y i)} {f : ∀ i, Y i → Bits}
    (w : Archive.Visible Γ f l) :
    Archive.Visible Γ (fun i (z : Y i × Y i) => Replay.receipts ([f i z.1,f i z.2].map id))
      (fun i => (l i) ×ˢ (l i)) := by
  let n := fun i => (l i).length
  let k := fun z : Σ i, Fin (n i) => n z.1
  let e := fun z : Σ i, Fin (k i) => f z.1.1 ((l z.1.1).get z.1.2)
  let h := fun z : Σ i, Fin (k i) => f z.1.1 ((l z.1.1).get z.2)
  have r := (Archive.single (f := id) (x := e) (w.entries.liftFin k)).append
    (Archive.single (f := id) (x := h) (w.liftFin n).entries)
  have v := Archive.product (f := fun i (z : Y i × Y i) =>
    Replay.receipts ([f i z.1,f i z.2].map id)) l l (fun _ => id) w.count w.count r
  exact v.congr fun _ => List.map_id _

theorem pair_rows (s : Space Γ u m) :
    Archive.Visible Γ (fun i => both (u i)) (fun i => (pairList (u i).table (m i)).elements) := by
  exact duplicate s.rows
