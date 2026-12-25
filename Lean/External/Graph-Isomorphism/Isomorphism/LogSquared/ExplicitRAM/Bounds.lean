module

public import Isomorphism.LogSquared.ExplicitRAM.Deck
public import Isomorphism.LogSquared.WholeRate

@[expose] public section

/-!
# Length and occurrence bounds before installing a child

The preparation program bounds the whole saved input, including the
denominator. The matcher charge counts occurrences. Compactness is
needed only for questions the matcher actually asks.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

open GI.LogSquared.Feedback

variable (main : GI.CFSG)

namespace Job

variable (x : Job)

theorem before_le : x.before.length ≤ x.N := by
  unfold Instance.before N size
  omega

theorem body_paid :
    Paid N (degree (deck main)) (fun x => (x.deck main).body.length) := by
  obtain ⟨p,t,h⟩ := paid
  refine ((Paid.input N (degree (deck main))).add
    (show Paid N (degree (deck main)) (fun y => LogSquaredBudget 0 t y.N y.d)
      from ⟨0,t,fun _ => le_rfl⟩)).mono ?_
  intro y
  have charge : Charge (p 0) 0 y.before y.after (LogSquaredBudget 0 t y.N y.d) :=
    fun s hs _ => h 0 _ _ _ _ s hs
  have le := charge.length.trans (Nat.add_le_add_right y.before_le _)
  rw [← y.body_eq main,CoreRAM.header,List.length_append] at le
  exact (Nat.le_add_left _ _).trans le

theorem count_paid :
    Paid N (degree (deck main)) (fun x => (x.deck main).log.length) := by
  let r := Matching.rates.localPrice.calls
  refine ⟨r.param,Matching.packetPower 1*r.size,fun y => ?_⟩
  dsimp only
  erw [y.log_eq,List.length_map]
  have h := Matching.solve_price y.session.H main y.hd (Nat.le_add_right _ _)
    (prepare y.q).visible y.f
  exact h.2.1.trans (Matching.rate r y.d (ready_size y.q y.d))

theorem shape (j : Internal x.d) (h : j ∈ x.requests main) :
    Matching.Reached x.d x.m j ∧ x.d+j.measure ≤ (x.N+2)^11 := by
  have t := play_shape main x.hd x.bound x.q x.f j h
  exact ⟨t,Whole.packet (by unfold N size; omega) (by unfold N size; omega) t⟩

theorem questions (z : Bits × Bits) (hz : z ∈ (x.deck main).log) :
    z.1.length ≤ (x.N+2)^11 := by
  rw [x.log_eq] at hz
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp hz
  apply le_trans _ (x.shape main j h).2
  exact (Nat.le_add_left _ 16).trans (Nat.le_add_left _ x.d)

end Job

end GI.LogSquared.Explicit.Wire
end
