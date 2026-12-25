module

public import Isomorphism.LogSquared.MatchRAM.Deck

@[expose] public section

/-! # List access by arbitrary occurrences in a faithful representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}

theorem Ready.lift (w : Ready Γ a) (n : α → ℕ) :
    Ready (Γ.bindFin n) (fun z => a z.1) :=
  ⟨w.size.liftFin n,PermList.liftFin w.rows n⟩

theorem Items.lift (h : Items Γ a l) (n : α → ℕ) :
    Items (Γ.bindFin n) (fun z => a z.1) (fun z => l z.1) := PermList.liftFin h n

theorem Mark.lift (h : Mark Γ a x) (n : α → ℕ) :
    Mark (Γ.bindFin n) (fun z => a z.1) (fun z => x z.1) := Scan.Table.liftFin h n

theorem Mark.mul (h : Mark Γ a x) (g : Mark Γ a y) (w : Ready Γ a) :
    Mark Γ a (fun i => x i * y i) := by
  apply Word.congr (Scan.Table.mul h g w.size)
  intro i
  simp only [map_mul]

theorem Mark.eq (h : Mark Γ a x) (g : Mark Γ a y) (w : Ready Γ a) :
    Num Γ (fun i => bit (x i = y i)) := by
  apply (QuarticProjection.equal w.size h g).congr
  intro i
  exact congrArg bit (propext (a i).inj.eq_iff)

theorem Items.count (h : Items Γ a l) : Num Γ (fun i => (l i).length) :=
  (PermList.count h).congr fun _ => List.length_map _

theorem Items.entries (h : Items Γ a l) (w : Ready Γ a) :
    Mark (Γ.bindFin fun i => (l i).length) (fun z => a z.1) (fun z => (l z.1).get z.2) :=
  Atom.Probe.entries (l := l) (f := fun i => ⇑(a i).act) h w.size

theorem Items.visible (h : Items Γ a l) (w : Ready Γ a) :
    Archive.Visible Γ (fun i => (a i).mark) l :=
  Archive.visible h.count (h.entries w)

theorem items (h : Archive.Visible Γ (fun i => (a i).mark) l) :
    Items Γ a l :=
  Atom.Probe.mapTables (l := l) (fun i => (a i).act) h.count h.entries

end GI.LogSquared.Wide.Wire.MatchPlay
end
