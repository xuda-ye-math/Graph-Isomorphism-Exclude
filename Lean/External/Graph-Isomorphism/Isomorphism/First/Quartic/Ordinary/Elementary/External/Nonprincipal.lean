module

public import Isomorphism.SingleExponential.Ordinary.Selected
public import Isomorphism.First.Enumeration.Nonprincipal
public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Problem
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Split
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# Reading and executing both outcomes of a failed origin test
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers


variable {α : Type} {Γ : Formula.Context α}
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

structure Fields (Γ : Formula.Context α) (T : ∀ d, 5 ≤ d → Tables.Reduction r d)
    (b : α → Problem) : Prop where
  ready : Ready Γ T (fun i => (b i).s)
  data : Affine.Data Γ (M := fun i => (b i).M) (fun i => (b i).u) (fun i => (b i).x)
  clean : ∀ i, (b i).clean

namespace Fields

variable {b : α → Problem} (h : Fields Γ T b)

include h

theorem reindex {β : Type} (e : β → α) : Fields (Γ.reindex e) T (fun i => b (e i)) :=
  ⟨h.ready.reindex e,h.data.reindex e,fun i => h.clean (e i)⟩

variable (hn : ∀ i, (b i).x.origin = none)

theorem first :
    Word Γ (fun i => Affine.Nonprincipal.dispatch (b i).u ((b i).first (hn i)).out) :=
  Affine.Nonprincipal.first h.data (fun i => (b i).view)
    (fun i => (b i).hs) (fun i => (b i).x.origin_none (hn i))

theorem playHit (y : ∀ i, (b i).x.Reply)
    (hy : ∀ i, ((b i).first (hn i)).out = .inl (y i)) :
    Plays Γ (fun i => (b i).log) (fun i => (b i).reply) := by
  have a := Affine.Data.firstHit (fun i => ((b i).first (hn i)).out) (h.first hn) y hy
  have e := fun i => (b i).hit (hn i) (y i) (hy i)
  exact (Plays.done a).congr (fun i => (e i).1.symm) fun i => (e i).2.symm

variable (w : ∀ i, (b i).x.Seed) (hw : ∀ i, ((b i).first (hn i)).out = .inr (w i))

include hw

theorem visible :
    Word Γ (fun i => (((b i).grid (hn i) (w i)).packet ((b i).M.available (b i).hg)).encode) := by
  have a := h.data.firstSeed (fun i => ((b i).first (hn i)).out) (h.first hn)
    (fun i => (b i).view) w hw
  by_cases hα : Nonempty α
  · exact a.selectedPacket h.data (fun i => (b i).hs) (fun i => (b i).x.origin_none (hn i))
      (b hα.some).main h.ready.degree (fun i => (b i).s.hd) h.ready.scale (fun i => (b i).hg)
  · exact (Word.const Γ []).congr fun i => (hα ⟨i⟩).elim

theorem playSeed (good : TableRAM.EnumerationComputes T Timing.work) :
    Plays Γ (fun i => (b i).log) (fun i => (b i).reply) := by
  have valid : ∀ i, (b i).s.valid (Table.run (b i).s.T ((b i).limits (hn i) (w i))) := by
    intro i z hz
    apply h.clean i z
    rw [(b i).seed (hn i) (w i) (hw i)]
    exact hz
  apply (h.ready.table good (fun i => (b i).limits (hn i) (w i))
    (h.visible hn w hw) valid).congr
  · intro i
    unfold Problem.log
    rw [(b i).seed (hn i) (w i) (hw i)]
    rfl
  intro i
  unfold Problem.reply
  rw [(b i).seed (hn i) (w i) (hw i)]
  exact Affine.Seed.reply_eq (b i).view (b i).hg _

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
