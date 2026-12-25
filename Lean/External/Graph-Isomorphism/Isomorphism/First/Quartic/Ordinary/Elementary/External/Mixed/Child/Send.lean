module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Action

@[expose] public section

/-!
# A complete physical message for each child request
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {u : α → Hit}

namespace Ready

variable (h : Ready Γ u)
include h

theorem display (q : ∀ i, (u i).b.taskType) :
    Mixed.Cover.Feed Γ (fun i => ((u i).child (q i)).a) := by
  have e := h.surface.visible.child (fun i => (u i).b.i) h.surface.shown
  obtain ⟨B,hB,hb⟩ := e.budget
  refine ⟨e.count,e.degree,?_,h.surface.rates.parameter,h.surface.actual,
    fun i => (u i).childGood (q i) (h.surface.visible.display.good i)⟩
  exact Principal.Grade.power (Num.const _ 2) e.count hB (fun _ => by decide) hb

variable (op : UnitRAM.Serves) (budget : Budget) (q : ∀ i, (u i).b.taskType)
    (hq : Word Γ (fun i => (u i).b.taskWord (q i)))
include op budget hq


set_option maxHeartbeats 550000 in
theorem generators : Mail.Generators Γ (fun i => (u i).child (q i)) where
  prime := h.surface.visible.seen.prime
  n := h.surface.k
  m := Ready.dimension (u := u) h op budget q hq
  source := Ready.source (u := u) h op q hq
  target := Ready.aligned (u := u) h op q
  coeffAt e k he r s hr hs :=
    Ready.coeffAt (u := u ∘ e) (h.pull e k he) op budget (fun i => q (e i))
      (hq.pull e k he) r s hr hs
  actions := Ready.actions (u := u) h q

set_option maxHeartbeats 500000 in
theorem send : Word Γ (fun i => Mail.packet ((u i).child (q i))) := by
  have colors := h.surface.visible.colors.below (fun i => (u i).b.i)
    (fun i => (u i).issue (q i)) (fun i => (u i).valid (q i))
    (fun i => (u i).b.coeffBasis (q i).1) h.surface.shown
  exact Mail.packet_of_generators (generators h op budget q hq) (display h q)
    (h.surface.visible.child (fun i => (u i).b.i) h.surface.shown) h.surface.ambient colors

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

