module

public import Isomorphism.LogSquared.LightRAM.Valid

@[expose] public section

/-! # Supply the physical action, ordered row selection and counters at every visit -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

structure Visible (aux : Solver) (Γ : Context α) (x : α → Job) : Prop where
  valid : ∀ i, Valid aux (x i)
  data : Wire Γ x
  field : Nonunit.Visible Γ (fun i => (x i).B.e)
  origin : Num Γ (fun i => (x i).dim)
  act : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e → CanAct Δ (x ∘ e)
  panel : Panel Γ x
  threshold : Num Γ (fun i => 2^(x i).B.t)
  counters : Counters Γ x

structure Initial (aux : Solver) (Γ : Context α) {r : α → Job}
    (s : ∀ i, Source (r i)) : Prop where
  valid : ∀ i, Valid aux (r i)
  data : Wire Γ r
  field : Nonunit.Visible Γ (fun i => (r i).B.e)
  origin : Num Γ (fun i => (r i).dim)
  act : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e → OnTail Δ (r ∘ e)
  access : Access Γ s
  degree : ∀ i, (r i).N.degree = (r i).A.W.D

theorem Visible.pull (h : Visible aux Γ x) (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Visible aux Δ (x ∘ e) := by
  refine ⟨fun i => h.valid (e i),h.data.pull e k he,h.field.weaken ⟨k,he⟩,
    h.origin.pull e k he,?_,h.panel.pull e k he,h.threshold.pull e k he,h.counters.pull e k he⟩
  intro γ Θ f inc
  exact h.act (e := e ∘ f) ⟨inc.port ∘ k,fun j i => (inc.value (k j) i).trans (he j (f i))⟩

namespace Initial

variable {s : ∀ i, Source (r i)} (h : Initial aux Γ s)
include h

theorem numbers : Job.Numbers Γ r :=
  ⟨h.data.prime,h.field.size,h.origin,h.data.n,h.data.m,h.data.degree,h.data.width,
    Atom.Probe.count (l := fun i => (r i).N.R.ambient) (f := fun i => (r i).amb) h.data.ambient,
    Atom.Probe.count (l := fun i => (r i).N.R.actual) (f := fun i => (r i).act) h.data.actual⟩

theorem step {e : β → α} (inc : Inclusion Γ Δ e) (y : β → Job)
    (hy : ∀ i, (machine Job.packet).Visit (r (e i)) (y i))
    (hw : Word Δ (fun i => (y i).packet)) : Visible aux Δ y := by
  have link := fun i => (r (e i)).from_visit (h.valid (e i)).frame (hy i)
  have v := fun i => (h.valid (e i)).reached (hy i)
  have tr := fun i => (v i).tracked
  have w := packet_iff.mp hw
  have act : ∀ {γ : Type} {Θ : Context γ} {f : γ → β}, Inclusion Δ Θ f →
      CanAct Θ (y ∘ f) := by
    intro γ Θ f u
    have a : Inclusion Γ Θ (e ∘ f) :=
      ⟨u.port ∘ inc.port,fun j i => (u.value (inc.port j) i).trans (inc.value j (f i))⟩
    exact restrictAction (r := r ∘ (e ∘ f)) (h.field.weaken a) (h.origin.weaken a)
      (h.act a) (fun i => link (f i)) (w.pull f u.port u.value)
  choose z f eq _ _ using link
  have he := funext eq
  subst y
  have a := (h.access.pull e inc.port inc.value).reframe z f
  exact ⟨v,w,h.field.weaken inc,h.origin.weaken inc,act,
    a.panel w tr,a.threshold,a.counters w tr⟩

theorem answer (step : ∀ {β : Type} {Δ : Context β} {y : β → Job},
    Visible aux Δ y → Actions Δ y Job.packet) : Word Γ (fun i => (r i).answer) := by
  obtain ⟨_,hn,limit⟩ := h.access.room
  refine solve h.numbers (fun i => (h.valid i).tracked) h.degree (packet_iff.mpr h.data) hn limit ?_
  intro β Δ e k he y hy w
  exact step (h.step (e := e) ⟨k,he⟩ y hy w)

end Initial

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
