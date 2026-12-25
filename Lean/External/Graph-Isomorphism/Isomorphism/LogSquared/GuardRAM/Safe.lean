module

public import GIReduce.Bound.LogSquared.VectorEntry.Split
public import Isomorphism.LogSquared.GuardRAM.Reentry

@[expose] public section

/-! # Reachable jobs with recorded auxiliary side conditions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable (X : Tariff.Auxiliary.{i}) (H : X.Job → Prop) (z : (Track.family R e X).Node)

def Safe (visits : List ((Track.family R e X).Child z)) : Prop :=
  ∀ w ∈ visits, Sum.elim (fun y : Track.Ticket R e => GI.RAM.FrameTable.Pointwise y.frame)
    H ((Track.family R e X).next z w)

variable {X z}

theorem safe_nil : Safe X H z [] := fun _ hw => (List.not_mem_nil hw).elim

theorem safe_only {visits : List ((Track.family R e X).Child z)}
    (h : Stages.Only X z visits) : Safe X H z visits := by
  intro w hw
  have g := h w hw
  generalize (Track.family R e X).next z w = next at g ⊢
  cases next
    <;> first | exact g | exact False.elim g

structure Permits (inc : (vectors R e).Inclusion X)
    (aux : (fullAttachments R e).Inclusion X) : Prop where
  vector : ∀ a : Child R e, a.frame.points.Nodup → H (inc.place a)
  attach : ∀ a : FullAttachment R e, a.parent.frame.points.Nodup → a.gate → H (aux.place a)

def Honest (go : Track.Respond R e X c l t z) (f : Inputs R c l t) : Prop :=
  (∀ q, Wide.valid q (f q)) ∧
  ∀ w, (Track.family R e X).Good ((Track.family R e X).next z w) ((go w).run f)

end GI.LogSquared.Wide.VectorEntry
end
