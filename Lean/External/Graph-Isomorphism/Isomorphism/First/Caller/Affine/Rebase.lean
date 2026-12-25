module

public import Isomorphism.First.Caller.Affine.Inner

@[expose] public section

/-!
# Restoring the actual request alphabet after the lower traversal

The widened budget is used only in the proof of the question cap.
Reindexing the trace neither inserts actions nor changes physical
responses, including their projected generator order.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {d a k : ℕ} {α : Type} {r : Rates} (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (Fixed.Power.rates r 13))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)
    (D : Command w h hf r α)

abbrev answers := Fixed.Power.induced (w.firstBase h hf) r (w.firstTable h hf) 13
  (Fixed.Power.size (w.firstBase h hf) (w.firstTable h hf) 13) f

abbrev resize := Fixed.Power.resize (w.firstBase h hf) r (w.firstTable h hf) 13
  (Fixed.Power.size (w.firstBase h hf) (w.firstTable h hf) 13) D

theorem answers_good
    (hv : ∀ q : w.FirstTask h hf (Fixed.Power.rates r 13), q.val.Good w.p (f q)) :
    ∀ q : r.Request (base w h hf) (w.firstTable h hf), q.val.Good w.p (answers w h hf f q) :=
  fun q => hv (forward w h hf r q)

theorem transfer {s t : State} {b : Block} {n : ℕ}
    (hr : LocalRun (port k w h hf (answers w h hf f)) b s t (D.requests (answers w h hf f)) n) :
    LocalRun (Resolve.rawPort k w h hf f) b s t ((resize w h hf D).requests f) n := by
  rw [resize,Fixed.Power.resize_requests]
  exact relabel (forward w h hf r) (fun _ _ _ hi => hi) hr

theorem price_eq :
    work w h hf f x (resize w h hf D) = price w h hf (answers w h hf f) x D := by
  rw [work,cost,resize,Fixed.Power.resize_cost,Fixed.Power.resize_requests,List.map_map]
  rfl

theorem charge_le {r : Rates} (f : w.FirstReplies h hf r)
    (D : Dialogue r w h hf α) (i : ℕ) :
    work w h hf f x D ≤ work w h hf f x (.charge i D) := by
  simp only [work,cost,Query.localCost,Query.requests]
  omega

theorem width_le {r : Rates} (f : w.FirstReplies h hf r) (D : Dialogue r w h hf α) :
    width (w.firstBase h hf) (w.firstTable h hf) + 1 ≤ (work w h hf f x D)^142 := by
  let N := work w h hf f x D
  have h₂ : 2 ≤ N := by unfold N work cost; omega
  have hn : span (w.firstBase h hf) (w.firstTable h hf) ≤ N+16 := by
    unfold N work cost span Tables.Input.measure Orbits.bits
    omega
  have h₁ : N + 16 ≤ N^5 := by
    have h₀ : 16 ≤ N^4 := Nat.pow_le_pow_left h₂ 4
    rw [Nat.pow_succ]
    nlinarith
  have hq := Nat.pow_le_pow_left (hn.trans h₁) 28
  have hp : 1 ≤ N^(5*28) := Nat.one_le_pow _ _ (by omega)
  have he : 4 ≤ N^2 := Nat.pow_le_pow_left h₂ 2
  rw [← Nat.pow_mul] at hq
  unfold width
  change _ ≤ N^(2 + 5*28)
  rw [Nat.pow_add]
  have := Nat.mul_le_mul_right (N^(5*28)) he
  omega

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine

