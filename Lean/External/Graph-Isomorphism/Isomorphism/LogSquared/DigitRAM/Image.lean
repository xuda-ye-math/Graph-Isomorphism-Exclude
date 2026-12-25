module

public import Isomorphism.LogSquared.DigitRAM.Clip

@[expose] public section

/-! # Reading the small wreath action one coordinate at a time -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

open GI.RAM.ShortRead
open GI.Faithful.Window
open GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.RAM.Quartic
namespace Base
variable (K : Cyclic.Block) {d n : ℕ}
open GI.RAM.ShortRead.Second (answer)
open GI.LogSquared.ScalarTable (small)
variable {δ m : α → ℕ} (q : ∀ i, TopQuestion (δ i))
    (π : ∀ i, (q i).J.cover.group →* Perm (m i))

def Readable : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α) (_ : Inclusion Γ Δ e)
    (g : ∀ i, (q (e i)).J.cover.group),
    Scan.Table Δ (fun i => (g i).val) → Scan.Table Δ (fun i => π (e i) (g i))

variable (hm : Num Γ m) (r : Readable (Γ := Γ) q π) (b : Num Γ (fun i => (q i).q))
include hm r b

theorem entry (g : ∀ i, (q i).Source)
    (h : Row Γ (fun i => Faithful.Packet.row (g i))) :
    Scan.Table Γ (fun i => small (q i) (π i) (g i)) := by
  let k := fun i => (q i).q
  have d := r (Δ := Γ.bindFin k) Sigma.fst ⟨some,fun _ _ => rfl⟩
    (fun z => (g z.1).base z.2) h.base
  exact row_table (fun i => Short.ambient (m i))
    (fun i => Wreath.map (Fin (k i)) (π i) (g i)) hm b ⟨h.outer,d⟩

theorem image (z : ∀ i, GeneratorCoset (q i).Source)
    (h : ShortRead.Rows Γ (fun i => Faithful.Packet.rows (z i))) :
    Word Γ (fun i => (Payload.cosetCodec _).put ((z i).project (small (q i) (π i)))) := by
  let l := fun i => (z i).generators
  let k := fun i => (l i).length
  have n : Num Γ k := h.count.congr fun _ => List.length_map _
  have rows := ShortRead.Rows.mapped (l := l) (f := fun _ => Faithful.Packet.row) h
  have a := entry (Γ := Γ.bindFin k) (fun i => q i.1) (fun i => π i.1)
    (hm.liftFin k) (fun e inc => r (Sigma.fst ∘ e) ⟨inc.port ∘ some,fun j i => inc.value (some j) i⟩)
    (b.liftFin k) (fun i => (l i.1).get i.2) rows
  exact Word.append (Atom.Probe.mapTables (l := l) (fun i => ⇑(small (q i) (π i))) n a)
    (entry q π hm r b (fun i => (z i).rep) h.rep)

end Base

end GI.LogSquared.DigitRAM
end
