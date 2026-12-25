module

public import Isomorphism.First.Quartic.Ordinary.RowControl.Probe
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Turns

@[expose] public section

/-!
# A linked walk with the actual short-answer provider

The table reduction and its answers remain fixed for every turn.
Consequently the existing exactness and width lemmas imply the
screen condition for each nonempty intermediate answer.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers


namespace Walk

structure Job (r : Tables.Rates) where
  x : Port r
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
  C : t.MovingRows a
  p : GI.Bound.Monomial
  H : Linked.Input.CompactRows.Access t l x.F x.c r p a
  pad : l*(k+1) ≤ t.width^3
  link : Linkage (S := t.S) A t.source

attribute [instance] Job.groupG Job.groupQ Job.equality

namespace Job

variable {r : Tables.Rates} (w : Job r)

abbrev R := w.C.turns w.A w.x.T w.H w.pad w.link

structure Valid : Prop where
  correct : w.x.T.Correct
  priced : w.x.T.Priced
  good : ∀ q : w.x.Task, q.val.Good (w.x.f q)

variable (i : Fin w.k) (c : Fin w.n → Bool) (u : ℕ)

abbrev action := w.t.cover.comp (w.t.S.isotropy i).subtype
abbrev value := w.x.output (w.R.walk i c u)
abbrev state := Solvable.reply (w.action i) (w.value i c u)
abbrev turn := w.R.turn i c u (w.value i c u)

theorem screened (valid : w.Valid) (z : GeneratorCoset (w.t.S.isotropy i))
    (hz : w.value i c u = some z) : w.t.screen w.A i u z = true := by
  have result := w.R.walk_exact i c u w.x.f valid.correct valid.priced (fun y _ => valid.good y)
  rw [show (w.R.walk i c u).run w.x.f = some z from hz] at result
  exact w.t.screen_of_exact w.A i u z result (w.R.walk_width i c u w.x.f z hz)

end Job

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {w : α → Job r}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

structure Known (Γ : Formula.Context α) (w : α → Job r) : Prop where
  data : Focus.Data Γ (fun b => (w b).t)
  parts : Regions Γ (fun b => (w b).A)
  action : PermList Γ (fun b => (w b).t.numbered.gens.map (w b).A.action.toPerm)
  control : Focus.Control Γ (fun b => (w b).t) (fun b => (w b).C)
  tables : TablesAt Γ (fun b => (w b).x)
  valid : ∀ b, (w b).Valid

theorem Known.pull (h : Known Γ w) {β : Type} {Δ : Formula.Context β}
    (e : β → α) (inc : Inclusion Γ Δ e) : Known Δ (fun b => w (e b)) :=
  ⟨h.data.pull e inc.port inc.value,h.parts.pull e inc.port inc.value,
    Word.pull h.action e inc.port inc.value,h.control.pull e inc.port inc.value,
    TablesAt.pull (x := fun b => (w b).x) (Γ := Γ) h.tables e inc.port inc.value,fun b => h.valid (e b)⟩

theorem Known.reindex (h : Known Γ w) {β : Type} (e : β → α) :
    Known (Γ.reindex e) (fun b => w (e b)) := h.pull e ⟨id,fun _ _ => rfl⟩

end Walk
end GI.Quartic.OrdinaryRAM.Regular.RowFocus

