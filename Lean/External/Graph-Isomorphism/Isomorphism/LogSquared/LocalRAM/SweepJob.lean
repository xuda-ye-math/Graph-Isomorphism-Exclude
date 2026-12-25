module

public import Isomorphism.LogSquared.LocalRAM.SweepPort

@[expose] public section

/-! # A linked walk with a fixed table provider and its actual replies -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

structure Job where
  x : Port
  m : ℕ
  s : ℕ
  k : ℕ
  n : ℕ
  l : ℕ
  a : ℕ
  G : Type
  Q : Type
  [groupG : Group G]
  [groupQ : Group Q]
  [equality : DecidableEq G]
  t : Linked.Input x.d m s k n G Q
  A : Parts t.S.rows (Fin l)
  W : ℕ
  fee : ℕ
  space : Capacity x.F x.c x.w x.u x.N a Q
  packets : W^42 ≤ x.N
  width : t.width^3 ≤ W
  parts : l+1 ≤ t.width^3
  pad : l*(k+1) ≤ W
  C : t.MovingRows a
  link : Linkage (S := t.S) A t.source

attribute [instance] Job.groupG Job.groupQ Job.equality

namespace Job

variable (w : Job)

def R : Route w.t w.A w.x.F w.x.c w.x.w w.x.u w.x.N w.a w.W w.x.work w.x.calls :=
  ⟨w.x.tables,w.space,w.packets,w.width,w.parts,w.pad,w.C,w.link⟩

def Valid := ∀ q, Wide.valid q (w.x.f q)

variable (i : Fin w.k) (c : Fin w.n → Bool) (u : ℕ)

abbrev action := w.t.cover.comp (w.t.S.isotropy i).subtype
abbrev value := w.x.output (w.R.walk i c w.fee u)
abbrev state := Solvable.reply (w.action i) (w.value i c u)
abbrev turn := w.R.turn i c u w.fee (w.value i c u)

theorem screened (valid : w.Valid) (z : GeneratorCoset (w.t.S.isotropy i))
    (hz : w.value i c u = some z) : w.t.screen w.A i u z = true := by
  have result := w.R.walk_exact i c u w.fee w.x.f (fun y _ => valid y)
  rw [show (w.R.walk i c w.fee u).run w.x.f = some z from hz] at result
  exact w.t.screen_of_exact w.A i u z result (w.R.walk_width i c u w.fee w.x.f z hz)

end Job

variable {α : Type} {Γ : Formula.Context α} {w : α → Job}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

structure Known (Γ : Formula.Context α) (w : α → Job) : Prop where
  data : Focus.Data Γ (fun b => (w b).t)
  parts : Regions Γ (fun b => (w b).A)
  action : PermList Γ (fun b => (w b).t.numbered.gens.map (w b).A.action.toPerm)
  control : Focus.Control Γ (fun b => (w b).t) (fun b => (w b).C)
  tables : TablesPlay Γ (fun b => (w b).x)
  valid : ∀ b, (w b).Valid

theorem Known.pull (h : Known Γ w) {β : Type} {Δ : Formula.Context β}
    (e : β → α) (inc : Inclusion Γ Δ e) : Known Δ (fun b => w (e b)) :=
  ⟨h.data.pull e inc.port inc.value,h.parts.pull e inc.port inc.value,
    Word.pull h.action e inc.port inc.value,h.control.pull e inc.port inc.value,
    TablesPlay.pull (x := fun b => (w b).x) (Γ := Γ) h.tables e inc,fun b => h.valid (e b)⟩

theorem Known.reindex (h : Known Γ w) {β : Type} (e : β → α) :
    Known (Γ.reindex e) (fun b => w (e b)) := h.pull e ⟨id,fun _ _ => rfl⟩

end GI.LogSquared.Wide.Wire.Sweep
end
