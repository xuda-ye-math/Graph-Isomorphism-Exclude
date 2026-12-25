module

public import Isomorphism.LogSquared.MatchRAM.Model
public import GITheory.LogSquared.Models.MatrixCover

@[expose] public section

/-! # Reading the canonical quotient map returned by a successful comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay

variable {a : α → Deck} {d : α → Presentation}
    {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}
    {x : ∀ i, (d i).G} {y : ∀ i, (a i).G}

theorem inner_mark (v : CoordinateTable Γ u m d r)
    (h : Scan.Table Γ (fun i => (d i).act (x i))) :
    Mark Γ (fun i => Deck.ofCover (d i)) (fun i => QuotientGroup.mk' _ (x i)) :=
  element (d := d) v.rows.count v.permutations x h

theorem readout (w : Ready Γ a) (v : CoordinateTable Γ u m d r)
    (e : ∀ i, Decoded (a i).all (d i).table)
    (h : Scan.Table Γ (fun i => (d i).act (x i))) :
    Mark Γ a (fun i => (e i).readout (x i)) := by
  choose t ht eq using fun i => (e i).lookup
  let b := fun i => Deck.ofCover (d i)
  have p := recover (s := t) w v ht
  have hq := ready v
  have z := inner_mark (x := x) v h
  have q := lookup (a := b) (b := a) (s := fun i => (t i).map Prod.swap)
    (x := fun i => QuotientGroup.mk' _ (x i)) hq w (swap w hq p) z
  apply Word.congr q
  intro i
  exact congrArg (a i).mark (eq i (x i))

end GI.LogSquared.Wide.Wire.MatchPlay
end
