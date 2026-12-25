module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Record

@[expose] public section

/-!
# One advancing state of the projection algorithm

Both tests see the same target and the old algebra on the opposite
side. Successful tests provide two shifts and two new records.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Board

variable (q : Board)

def snapshot (R : q.Current) :=
  Double.join (q.vec R.target) (Double.join (q.saved R.records.left) (q.flip.saved R.records.right))

abbrev LeftPass (R : q.Current) := R.stage.Passes R.target q.l
abbrev RightPass (R : q.Current) := R.stage.flip.Passes R.target q.r

abbrev trialL (R : q.Current) := q.trial R.stage (q.second R) R.target
abbrev trialR (R : q.Current) := q.flip.trial R.stage.flip (q.first R) R.target

end Board

structure Live {α : Type} (Γ : Formula.Context α) (q : α → Board)
    (R : ∀ i, (q i).Current) : Prop where
  input : Visible Γ q
  state : Word Γ (fun i => (q i).snapshot (R i))

theorem Visible.initial {α : Type} {Γ : Formula.Context α} {q : α → Board}
    (h : Visible Γ q) :
    Live Γ q (fun i => (q i).initial) :=
  ⟨h,Double.join_word h.target (Double.join_word h.start h.flip.start)⟩

namespace Live

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}
    {R : ∀ i, (q i).Current} (h : Live Γ q R)
include h

theorem reindex (e : β → α) : Live (Γ.reindex e) (fun i => q (e i)) (fun i => R (e i)) :=
  ⟨h.input.reindex e,h.state.reindex e⟩

theorem parts :
    Word Γ (fun i => (q i).vec (R i).target) ∧
    Word Γ (fun i => (q i).saved (R i).records.left) ∧
    Word Γ (fun i => (q i).flip.saved (R i).records.right) :=
  ⟨(Double.read_join h.state).1,Double.read_join (Double.read_join h.state).2⟩

theorem first :
    Correction Γ (fun i => (q i).b) (fun i => ((q i).first (R i)).2) :=
  h.input.algebra _ h.parts.2.1

theorem second :
    Correction Γ (fun i => (q i).b) (fun i => ((q i).second (R i)).2) :=
  h.input.flip.algebra _ h.parts.2.2

theorem left :
    Test Γ q (fun i => (R i).stage) (fun i => (q i).second (R i)) (fun i => (R i).target) :=
  ⟨h.input,h.second,h.parts.1⟩

theorem right : Test Γ (fun i => (q i).flip) (fun i => (R i).stage.flip)
    (fun i => (q i).first (R i)) (fun i => (R i).target) :=
  ⟨h.input.flip,h.first,h.parts.1⟩

variable (u : ∀ i, (q i).LeftPass (R i)) (v : ∀ i, (q i).RightPass (R i))
    (hu : ∀ i, (q i).trialL (R i) = Stage.Trial.pass (u i))
    (hv : ∀ i, (q i).trialR (R i) = Stage.Trial.pass (v i))
include hu hv

theorem shifted :
    Word Γ (fun i => (q i).vec
      (GI.Auxiliary.Projection.shift (R i).target (GI.Auxiliary.Projection.extend (u i).unit)
        (GI.Auxiliary.Projection.extend (v i).unit))) := by
  have m := h.input.space.endRing.mul _ _ (h.right.shifted v hv) (h.left.shifted u hu)
  apply (h.input.space.eval _ m _ h.parts.1).congr
  intro i
  rw [GI.Auxiliary.Projection.shift,mul_inv_rev,Side.correction,Side.correction]
  rfl

theorem advance :
    Word Γ (fun i => (q i).snapshot
      ((R i).advance (q i).b (q i).a.2 (q i).c.2 (u i) (v i))) :=
  Double.join_word (h.shifted u v hu hv) (Double.join_word
    (h.left.save u hu (fun i => (R i).records.right.size (q i).b (q i).c.2))
    (h.right.save v hv (fun i => (R i).records.left.size (q i).b (q i).a.2)))

end Live

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
