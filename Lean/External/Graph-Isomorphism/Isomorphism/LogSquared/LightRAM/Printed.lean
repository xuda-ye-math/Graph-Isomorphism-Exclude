module

public import Isomorphism.LogSquared.LightRAM.Paths
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Jobs
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Cosets

@[expose] public section

/-! # Read the ordered branch transcripts and merge the cell reply -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {x : α → Job}

structure Printed (aux : Solver) (Γ : Formula.Context α) {x : α → Job}
    (p : ∀ i, Dialogue (x i)) : Prop where
  correct : ∀ i, (p i).Correct
  presented : Visible aux Γ x
  source : Cover.Shown Γ (fun i => Cover.board (x i).x) (fun i => (p i).source)
  target : Cover.Shown Γ (fun i => Cover.board (x i).x) (fun i => (p i).target)
  cut : Num Γ (fun i => 48^(p i).source.card)
  jobs : Num Γ (fun i => 2^BudgetTest.charge (p i).source.card (x i).B.t)
  cap : Num Γ (fun i => (p i).cap)
  solve : Physical aux
  choices : Choices

namespace Printed

variable {p : ∀ i, Dialogue (x i)} (h : Printed aux Γ p)
include h

theorem surface : View aux Γ (fun i => (p i).batch) :=
  ⟨h.presented,h.source,h.cut,h.jobs⟩

theorem threads : Archive.Visible Γ (fun i => Pullback.coset (x i).act)
    (fun i => (p i).threads) :=
  h.surface.branches (fun i => (p i).j) h.target

theorem active : Active aux (Γ.bindFin (fun i => (p i).threads.length))
    (fun z => (p z.1).path ((p z.1).threads.get z.2)) := by
  exact ⟨h.surface.liftFin _,h.target.liftFin _,
    @Archive.Visible.entries α Γ (fun i => GeneratorCoset (x i).N.L)
      (fun i => Pullback.coset (x i).act) (fun i => (p i).threads) h.threads,
    h.cap.liftFin _,h.solve,fun z => (h.presented.valid z.1).chosen⟩

theorem outgoing : Archive.Records Γ Prod.fst (fun i => (p i).journal) := by
  have sent := h.active.send (fun z => (p z.1).service (h.correct z.1)) h.choices
  have all := Archive.join (fun i => (p i).threads) (fun i => (p i).trips (h.correct i))
    (Archive.Visible.count h.threads) sent
  exact all.congr fun i => ((p i).records (h.correct i)).symm

theorem incoming (d : Archive.Records Γ Prod.snd (fun i => (p i).journal)) :
    Word (Γ.bindFin (fun i => (p i).threads.length)) (fun z =>
      Pullback.reply (x z.1).act ((p z.1).answer (h.correct z.1) ((p z.1).threads.get z.2))) := by
  have sent := h.active.send (fun z => (p z.1).service (h.correct z.1)) h.choices
  have data := Archive.each (fun i => (p i).threads) (fun i => (p i).trips (h.correct i))
    sent (d.congr fun i => (p i).records (h.correct i))
  exact h.active.read (fun z => (p z.1).service (h.correct z.1)) data

theorem output (d : Archive.Records Γ Prod.snd (fun i => (p i).journal)) :
    Word Γ (fun i => (p i).output) := by
  have outer : Outer.Input Γ (fun i => (x i).x) :=
    h.presented.panel.input
  have g := outer.collect (X := fun i => GeneratorCoset (x i).N.L)
    (fun i => (p i).threads) (fun i => (p i).answer (h.correct i))
    (Archive.Visible.count h.threads) (h.incoming d)
  exact Word.congr g fun i => congrArg (Pullback.reply (x i).act)
    ((p i).merged (h.correct i)).symm

end Printed

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
