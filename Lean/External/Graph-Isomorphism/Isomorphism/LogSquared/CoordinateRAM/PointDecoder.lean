module

public import Isomorphism.LogSquared.MatchRAM.Fibers
public import Isomorphism.LogSquared.CoordinateRAM.PointRetainedImages

@[expose] public section

/-! # Read the projected rows of any trial using its actual returned relation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a : α → Deck} {j : ∀ i, Trial (a i).rows.length}



variable {d : α → Presentation} {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

def fromTrial (a : Deck) (d : Presentation) (x : d.G) : a.G :=
  let _ := d.table.equal
  Models.project ((d.table.run a.rows).getD []) x

theorem fromTrial_eq (a : Deck) (d : Presentation) (e : Decoded a.all d.table) :
    fromTrial a d = ⇑e.readout := by
  obtain ⟨t,ht,h⟩ := e.lookup
  funext x
  unfold fromTrial
  rw [ht]
  exact h x

theorem trialEntry {x : ∀ i, (d i).G} (w : Ready Γ a) (v : CoordinateTable Γ u m d r)
    (h : Scan.Table Γ (fun i => (d i).act (x i))) :
    Mark Γ a (fun i => fromTrial (a i) (d i) (x i)) := by
  let b := fun i => Deck.ofCover (d i)
  let t := fun i => ((d i).table.run (a i).rows).getD []
  have p := output w v
  have hq := ready v
  have z := inner_mark (x := x) v h
  exact lookup (a := b) (b := a) (s := fun i => (t i).map Prod.swap)
    (x := fun i => QuotientGroup.mk' _ (x i)) hq w (swap w hq p) z

def trialRows (a : Deck) (d : Presentation) := d.rows.map (fromTrial a d)

theorem trialImages (w : Ready Γ a) (v : CoordinateTable Γ u m d r) :
    Items Γ a (fun i => trialRows (a i) (d i)) := by
  apply items
  let n := fun i => (d i).n
  apply Archive.map (fun i => (d i).rows) (fun i => fromTrial (a i) (d i)) v.rows.count
  exact trialEntry (Γ := Γ.bindFin n) (d := fun z => d z.1)
    (x := fun z => (d z.1).rows.get z.2) (w.lift n) (v.lift n)
    ((full v).rows.entries (full v))

end GI.LogSquared.Wide.Wire.MatchPlay
end
