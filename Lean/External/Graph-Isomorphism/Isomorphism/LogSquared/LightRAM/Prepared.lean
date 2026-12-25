module

public import Isomorphism.LogSquared.LightRAM.Requests
public import Isomorphism.LogSquared.LightRAM.Comparison

@[expose] public section

/-! # Recover the ordered comparison from prime-field replies for all pure tails -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace Comparison
variable (c : Comparison)

abbrev wire := Solvable.reply c.b.f c.reply.answer
abbrev request (r : c.b.M) := (c.slice.request r).job

def Uses (aux : Solver) : Prop :=
  @Eq (GI.Auxiliary.Solver.{0,0} c.b.x.B.F) c.aux
    (SpanField.extend c.b.x.B.e (aux c.b.x.B.p))

abbrev response (r : c.b.M) := Solvable.reply c.slice.u (c.solve (r.val*c.z)).answer

def frontAt (aux : Solver) (r : c.b.M) := (c.request r).front ((c.request r).call aux)

set_option maxHeartbeats 1000000 in
theorem same {aux : Solver} (h : c.Uses aux) (r : c.b.M) :
    c.response r = c.frontAt aux r := by
  let := c.b.x.N.A.ambientEq
  exact congrArg (fun f : GI.Auxiliary.Solver.{0,0} c.b.x.B.F =>
    Solvable.reply c.slice.u (f (c.task (r.val*c.z)).input).answer) h

end Comparison

variable {c : α → Comparison}

structure Prepared (Γ : Context α) (c : α → Comparison) (aux : Solver) : Prop where
  display : Display aux Γ (fun i => (c i).slice)
  chosen : ∀ i, (c i).Uses aux

namespace Prepared

variable (h : Prepared Γ c aux)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Prepared Δ (c ∘ e) aux :=
  ⟨⟨h.display.visible.pull e k he,fun i => h.display.regular (e i),
    fun i => h.display.faithful (e i),h.display.shown.pull e k he,
    h.display.cap.pull e k he,h.display.source.pull e k he,h.display.target.pull e k he,
    h.display.tail.pull e k he⟩,fun i => h.chosen (e i)⟩

theorem readReplies
    (w : Word (Γ.bindFin fun i => (c i).slice.reps.length) (fun z =>
      (c z.1).frontAt aux ((c z.1).slice.reps.get z.2))) :
    Word (Γ.bindFin fun i => (c i).slice.reps.length) (fun z =>
      (c z.1).response ((c z.1).slice.reps.get z.2)) :=
  Word.congr w fun z => ((c z.1).same (aux := aux) (h.chosen z.1) _).symm

set_option maxHeartbeats 3000000 in
theorem assemble
    (w : Word (Γ.bindFin fun i => (c i).slice.reps.length) (fun z =>
      (c z.1).frontAt aux ((c z.1).slice.reps.get z.2))) :
    Word Γ (fun i => (c i).wire) := by
  have hr := h.readReplies w
  have ha := SplitRAM.merge (x := fun i => (c i).slice.full.job)
    (K := fun i => (c i).slice.H) (Y := fun i => (c i).b.I)
    (fun i => (c i).slice.split) (fun i => (c i).run)
    h.display.visible.total h.display.reps hr
  exact ha.congr fun i => congrArg (Solvable.reply (c i).b.f) (c i).merge.symm

end Prepared

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
