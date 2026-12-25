module

public import Isomorphism.SingleExponential.Auxiliary.Paths
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Jobs
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Cosets

@[expose] public section

/-!
# Reading and writing a full weighted cell

The same archive sizes drive both splitting the incoming answers
and joining the outgoing requests. The cover identity transports
the indices, the service and the entire trace simultaneously.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


variable {α : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

structure Printed (Γ : Formula.Context α) {x : α → Prime.Job}
    {C : ∀ i, (x i).N.Cover} (p : ∀ i, Panel (x i) (C i)) : Prop where
  correct : ∀ i, (p i).Correct
  presented : Prime.Visible Γ x
  regular : ∀ i, Anchored (x i).N.R.domain
  faithful : ∀ i, Span.Faithful (x i)
  genuine : ∀ i, Mail.Genuine (x i)
  source : Cover.Shown Γ (fun i => Cover.board (x i).a) (fun i => (p i).source)
  target : Cover.Shown Γ (fun i => Cover.board (x i).a) (fun i => (p i).target)
  cut : Num Γ (fun i => 48^(p i).source.card)
  jobs : Num Γ (fun i => 2^BudgetTest.charge (p i).source.card (x i).B.t)
  cap : Num Γ (fun i => (p i).cap)
  solve : ∃ aux : Solver, Physical aux ∧ ∀ i,
    @Eq (GI.Auxiliary.Solver.{0,0} (ZMod (x i).B.p)) (p i).aux (aux (x i).B.p)

namespace Printed

variable {p : ∀ i, Panel (x i) (x i).a.C} (h : Printed Γ p)
include h

theorem surface : View Γ (fun i => (p i).batch) :=
  ⟨h.presented,h.source,h.cut,h.jobs,h.regular,h.faithful,h.genuine⟩

theorem threads : Archive.Visible Γ (fun i => Pullback.coset (x i).act)
    (fun i => (p i).threads) :=
  h.surface.branches (fun i => (p i).j) h.target

theorem active : Active (Γ.bindFin (fun i => (p i).threads.length))
    (fun z => (p z.1).path ((p z.1).threads.get z.2)) := by
  obtain ⟨aux,hp,chosen⟩ := h.solve
  exact ⟨h.surface.liftFin _,h.target.liftFin _,
    @Archive.Visible.entries α Γ (fun i => GeneratorCoset (x i).N.L)
      (fun i => Pullback.coset (x i).act) (fun i => (p i).threads) h.threads,
    h.cap.liftFin _,aux,hp,fun z => chosen z.1⟩

theorem outgoing : Archive.Records Γ Prod.fst (fun i => (p i).journal) := by
  have sent := h.active.send (fun z => (p z.1).service (h.correct z.1))
  have all := Archive.join (fun i => (p i).threads) (fun i => (p i).trips (h.correct i))
    (Archive.Visible.count h.threads) sent
  exact all.congr fun i => ((p i).records (h.correct i)).symm

theorem incoming (d : Archive.Records Γ Prod.snd (fun i => (p i).journal)) :
    Word (Γ.bindFin (fun i => (p i).threads.length)) (fun z =>
      Pullback.reply (x z.1).act ((p z.1).answer (h.correct z.1) ((p z.1).threads.get z.2))) := by
  have sent := h.active.send (fun z => (p z.1).service (h.correct z.1))
  have data := Archive.each (fun i => (p i).threads) (fun i => (p i).trips (h.correct i))
    sent (d.congr fun i => (p i).records (h.correct i))
  exact h.active.read (fun z => (p z.1).service (h.correct z.1)) data

theorem output (d : Archive.Records Γ Prod.snd (fun i => (p i).journal)) :
    Word Γ (fun i => (p i).output) := by
  have outer : Outer.Input Γ (fun i => (x i).a) :=
    ⟨h.presented.display,h.presented.exposed⟩
  have g := outer.collect (X := fun i => GeneratorCoset (x i).N.L)
    (fun i => (p i).threads) (fun i => (p i).answer (h.correct i))
    (Archive.Visible.count h.threads) (h.incoming d)
  exact Word.congr g fun i => congrArg (Pullback.reply (x i).act)
    ((p i).merged (h.correct i)).symm

omit h in
theorem transfer {C : ∀ i, (x i).N.Cover} {v : ∀ i, Panel (x i) (C i)}
    (u : Printed Γ v) (e : ∀ i, (x i).a.C = C i) :
    Archive.Records Γ Prod.fst (fun i => (v i).journal) ∧
    (Archive.Records Γ Prod.snd (fun i => (v i).journal) → Word Γ (fun i => (v i).output)) := by
  have eq : C = fun i => (x i).a.C := funext fun i => (e i).symm
  subst C
  exact ⟨u.outgoing,u.output⟩

end Printed

end GI.RAM.Auxiliary.SingleExponential.Mixed
