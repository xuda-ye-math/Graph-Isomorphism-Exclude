module

public import Isomorphism.LogSquared.MatchRAM.Readout

@[expose] public section

/-! # Computing every fiber of the recovered quotient map -/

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

def Deck.full (b : Presentation) : Deck :=
  ⟨b.G,b.group,b.dec,b.n,b.act,b.faithful,b.rows,b.table.all⟩

theorem full (v : CoordinateTable Γ u m d r) :
    Ready Γ (fun i => Deck.full (d i)) := ⟨v.rows.count,v.permutations⟩

variable (w : Ready Γ a) (v : CoordinateTable Γ u m d r)
    (e : ∀ i, Decoded (a i).all (d i).table)

include w v

theorem image_entries :
    Mark (Γ.bindFin fun i => (d i).n) (fun z => a z.1)
      (fun z => (e z.1).readout ((d z.1).rows.get z.2)) := by
  let n := fun i => (d i).n
  exact readout (Γ := Γ.bindFin n) (d := fun z => d z.1)
    (x := fun z => (d z.1).rows.get z.2) (w.lift n) (v.lift n) (fun z => e z.1)
    ((full v).rows.entries (full v))

theorem projections :
    Items Γ a (fun i => (d i).rows.map (e i).readout) := by
  apply items
  exact Archive.map (fun i => (d i).rows) (fun i => ⇑(e i).readout)
    v.rows.count (image_entries w v e)

theorem fiber (h : Mark Γ a y) :
    Items Γ (fun i => Deck.full (d i)) (fun i => (d i).rows.filter
      (fun x => decide ((e i).readout x = y i))) := by
  let n := fun i => (d i).n
  have z := full v
  apply items
  apply (z.rows.visible z).filter (fun i x => decide ((e i).readout x = y i))
  exact ((image_entries w v e).eq (h.lift n) (w.lift n)).congr
    fun _ => congrArg bit (propext decide_eq_true_iff).symm

end GI.LogSquared.Wide.Wire.MatchPlay
end
