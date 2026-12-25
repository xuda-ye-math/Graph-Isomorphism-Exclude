module

public import Isomorphism.SingleExponential.Auxiliary.Comparison
public import Isomorphism.SingleExponential.Auxiliary.Access
public import Isomorphism.SingleExponential.Chief.Mixed.Grid
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Packet

@[expose] public section

/-!
# The mixed cell interface for weighted rows

The hypothesis on the row supplies the three actual scan counters.
A bound on the order of the batch group plays no role here. Child
packets use the original ordered basis and permutation formats.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula GI.RAM.ShortRead GI.Position GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential

variable {α : Type} {Γ : Context α} {t : α → Job}
    {i k : ∀ b, (t b).Index}

namespace Job

variable (j : Job)

abbrev packet := Mail.packet j.x
abbrev row (i : j.Index) := j.z.p.atRow i
abbrev cap (i : j.Index) := Presentation.auxCap (j.row i) (j.N.width j.A.W.e)

end Job

structure Cell (aux : Solver) (Γ : Context α) (t : α → Job)
    (i k : ∀ b, (t b).Index) : Prop where
  chosen : ∀ b, @Eq (GI.Auxiliary.Solver.{0,0} (ZMod (t b).B.p)) (t b).aux (aux (t b).B.p)
  tracked : ∀ b, (t b).tracked
  regular : ∀ b, Anchored (t b).N.R.domain
  faithful : ∀ b, Span.Faithful (t b).x
  genuine : ∀ b, Mail.Genuine (t b).x
  visible : Prime.Visible Γ (fun b => (t b).x)
  source : Cover.Shown Γ (fun b => Cover.board (t b).x.a) (fun b => (t b).row (i b))
  target : Cover.Shown Γ (fun b => Cover.board (t b).x.a) (fun b => (t b).row (k b))
  cap : Num Γ (fun b => (t b).cap (i b))
  cut : Num Γ (fun b => 48^((t b).row (i b)).card)
  jobs : Num Γ (fun b => 2^BudgetTest.charge ((t b).row (i b)).card (t b).B.t)

structure Cells (aux : Solver) : Prop where
  collect : ∀ {α : Type} {Γ : Context α} {t : α → Job} {i k : ∀ b, (t b).Index},
    Cell aux Γ t i k → Archive.Records Γ Job.packet (fun b => (t b).calls (i b) (k b))
  resolve : ∀ {α : Type} {Γ : Context α} {t : α → Job} {i k : ∀ b, (t b).Index},
    Cell aux Γ t i k → Archive.Records Γ Job.answer (fun b => (t b).calls (i b) (k b)) →
      Word Γ (fun b => Pullback.reply (t b).act ((t b).cell (i b) (k b)))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
