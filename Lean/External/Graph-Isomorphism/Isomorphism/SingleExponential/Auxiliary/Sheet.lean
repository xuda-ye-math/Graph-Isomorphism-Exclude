module

public import Isomorphism.SingleExponential.Auxiliary.Pairing

@[expose] public section

/-!
# Padded triple tables for independent products

A sheet stores a successful alignment and the replies to its recursive
questions. The three coordinates range over all masks of the ordered
batch. Ineligible pairs are padded exactly as in the subset solver.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset

open GI.Position.Batches.Context.Corrections
open GI.Position.BudgetTest
open GI.Tables.Subset (pad)

structure Sheet where
  w : Win
  result : w.b.taskType → Option (GeneratorCoset (Pairing.T w.b))

namespace Sheet

variable (s : Sheet)

abbrev b := s.w.b
abbrev valid := Admissible (X := s.b.I) (Nat.card s.b.I) s.b.x.B.t
abbrev row := Eligible s.b.I s.b.x.B.t
abbrev gens := productGenerators s.w.gs s.w.r.projected

abbrev entry (r t : s.row) :=
  GI.Position.Batches.Context.Corrections.entry s.b.trimMap s.b.x.B.t s.b.listed s.w.gs
    (s.w.taskList.map fun q => (q,s.result q)) r t

abbrev pieces (r t : s.b.rowType) (q : s.b.taskType) :=
  piece s.b.testMap r t (s.w.residual r) (q,s.result q)

theorem assembled (r t : s.row) :
    s.entry r t = GeneratorCoset.merge (s.w.taskList.map (s.pieces r.val t.val)) := by
  unfold entry GI.Position.Batches.Context.Corrections.entry
    GI.Position.Batches.Context.Corrections.pieces
  rw [List.map_map]
  rfl

abbrev cells :=
  let := BudgetTest.valid (X := s.b.I) s.b.x.B.t
  pad s.gens s.valid s.entry

def mode : Mode where
  G := Pairing.G s.b
  X := s.b.I
  d := s.b.panel.d
  ρ := Pairing.ρ s.b
  width := s.b.x.a.width
  u := Pairing.u s.b
  faithful := Pairing.faithful s.b
  gens := s.gens
  top := product_top _ _ s.w.top s.w.r.project_top
  solve := Pairing.solve s.b
  cells := s.cells

abbrev direct := BudgetTest.direct s.b.testMap (Letters.d s.b) s.b.x.B.t s.w.gs
  s.w.r.projected s.w.top s.w.r.project_top

abbrev solved := (s.direct.run s.entry).run (Pairing.solve s.b)

theorem agrees : s.mode.reply = Pullback.reply (Pairing.u s.b) s.solved := rfl

abbrev reader := s.b.x.childAct s.b.i
abbrev response (q : s.b.taskType) := Pullback.reply s.reader (s.result q)
abbrev replies := s.w.taskList.map s.response

end Sheet

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {s : α → Sheet}

structure Filled (Γ : Formula.Context α) (s : α → Sheet) : Prop where
  ready : Ready Γ (fun i => (s i).w)
  responses : Archive.Records Γ id (fun i => (s i).replies)

namespace Filled

variable (h : Filled Γ s)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Filled Δ (s ∘ e) :=
  ⟨h.ready.pull e k he,h.responses.pull e k he⟩

theorem reindex (e : β → α) : Filled (Γ.reindex e) (s ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Filled (Γ.bindFin n) (s ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem input : Input Γ (fun i => (s i).mode) where
  count := Rows.size h.ready.surface
  width := h.ready.surface.visible.total
  power := Rows.masks h.ready.surface
  actual := Ready.combined h.ready
  intersection e k he := (h.ready.surface.pull e k he).intersection
  movePoint e k he := Ready.movePoint (w := fun i => (s (e i)).w) (h.ready.pull e k he)

theorem tasks : Archive.Visible Γ (fun i => (s i).b.taskWord) (fun i => (s i).w.taskList) :=
  Rows.taskList h.ready (Ready.eligible h.ready)

theorem answers : Archive.Visible Γ (fun i => Pullback.reply (Pairing.v (s i).b) ∘
      (s i).result) (fun i => (s i).w.taskList) := by
  let n := fun i => (s i).w.taskList.length
  have w := h.ready.surface
  have a : Archive.Visible Γ (fun i => (s i).response)
      (fun i => (s i).w.taskList) := h.responses
  apply Archive.visible (Archive.Visible.count h.tasks)
  have v := (w.liftFin n).visible.exposed.ascendActual (fun z => (s z.1).b.roll)
    (fun z => (s z.1).b.i) ((w.visible.colors.retained (fun i => (s i).b.i) w.shown).liftFin n)
  exact v.reply (fun z => (s z.1).result ((s z.1).w.taskList.get z.2))
    (Archive.Visible.entries a)

end Filled
end GI.RAM.Auxiliary.SingleExponential.Mixed
