module

public import Isomorphism.LogSquared.LightRAM.Visited

@[expose] public section

/-! # Reduce physical replay to the cells and one restoration per successful frame -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}
open Mixed.Cover

structure Cell (aux : Solver) (Γ : Context α) (t : α → Job)
    (i k : ∀ b, (t b).Index) : Prop where
  visible : Visible aux Γ t
  source : Cover.Shown Γ (fun b => Cover.board (t b).x) (fun b => (t b).row (i b))
  target : Cover.Shown Γ (fun b => Cover.board (t b).x) (fun b => (t b).row (k b))
  cap : Num Γ (fun b => (t b).cap (i b))
  cut : Num Γ (fun b => 48^((t b).row (i b)).card)
  jobs : Num Γ (fun b => 2^GI.Position.BudgetTest.charge ((t b).row (i b)).card (t b).B.t)

structure Cells (aux : Solver) : Prop where
  collect : ∀ {α : Type} {Γ : Context α} {t : α → Job} {i k : ∀ b, (t b).Index},
    Cell aux Γ t i k → Archive.Records Γ Job.packet (fun b => (t b).calls (i b) (k b))
  resolve : ∀ {α : Type} {Γ : Context α} {t : α → Job} {i k : ∀ b, (t b).Index},
    Cell aux Γ t i k → Archive.Records Γ Job.answer (fun b => (t b).calls (i b) (k b)) →
      Word Γ (fun b => Pullback.reply (t b).act ((t b).cell (i b) (k b)))


namespace Visible

variable (h : Visible aux Γ x)
include h

theorem cell (i k : ∀ b, (x b).Index) (hi : Num Γ (fun b => (i b).val))
    (hk : Num Γ (fun b => (k b).val)) : Cell aux Γ x i k := by
  have vs : Shown Γ (fun b => board (x b).x) (fun b => (x b).row (i b)) :=
    Archive.Visible.get h.panel.rows i hi
  exact ⟨h,vs,Archive.Visible.get h.panel.rows k hk,h.counters.cap i vs,
    h.counters.cut i vs,h.counters.jobs i vs h.panel.input.masks.parameter⟩

theorem entries (a : Cells aux) : Entries Γ x Job.packet := by
  refine ⟨Archive.Visible.count h.panel.rows,?_⟩
  intro β Δ e k he i j hi hj
  have z := (h.pull (Δ := Δ) e k he).cell i j hi hj
  exact ⟨a.collect z,a.resolve z⟩

end Visible

def Restores (aux : Solver) :=
  ∀ {α : Type} {Γ : Context α} {x : α → Job}, Visible aux Γ x → Restore Γ x

theorem Initial.compute {s : ∀ i, Source (r i)} (h : Initial aux Γ s) (a : Cells aux)
    (b : Restores aux) : Word Γ (fun i => (r i).answer) := by
  apply h.answer
  intro β Δ y v
  exact ⟨v.data.total,v.entries a,v.panel.merge,b v⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
