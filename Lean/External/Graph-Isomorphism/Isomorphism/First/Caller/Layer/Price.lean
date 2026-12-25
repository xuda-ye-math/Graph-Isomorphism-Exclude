module

public import GIMachine.First.Layer.Loop
public import Isomorphism.First.Caller.Layer.Prepare
public import Isomorphism.First.Caller.Layer.Size

@[expose] public section

/-!
# One uniform charge for all hierarchy levels

The exponent covers each packet conversion and each full stage.
Only the number of rows is used to bound the number of stages. The
sum of the true request volumes stays in the base, so reusing a
reply never reduces the recorded cost.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Level GI.Tables

variable {deg k a d : ℕ} {r : Rates} {M : Orbits.Services r a}
    (P : Prepare) (B : Stage deg k M)

def prep (deg : ℕ) :=
  First.relocate 0 (30+(deg+4)) (P.program (30+(deg+4)+30))

def exponent := max (14*P.b) (max B.b (max (14*marker.b) (14*finish.b)))

def factor := 8 + P.A (30+(deg+4)+30) + B.A + marker.A + finish.A

def levelWork (N : ℕ) := factor P B * N^exponent P B

theorem power {u N A b e : ℕ} (hu : u ≤ N^14) (hN : 0 < N) (hb : 14*b ≤ e) :
    A*u^b ≤ A*N^e := by
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.pow_le_pow_left hu b)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right hN hb

theorem prep_fee {u N : ℕ} (hu : u ≤ N^14) (hN : 0 < N) :
    P.A (30+(deg+4)+30) * u^P.b ≤ P.A (30+(deg+4)+30) * N^exponent P B :=
  power hu hN (le_max_left _ _)

theorem mark_fee {u N : ℕ} (hu : u ≤ N^14) (hN : 0 < N) :
    marker.A * u^marker.b ≤ marker.A * N^exponent P B :=
  power hu hN (by unfold exponent; omega)

theorem finish_fee {u N : ℕ} (hu : u ≤ N^14) (hN : 0 < N) :
    finish.A * u^finish.b ≤ finish.A * N^exponent P B :=
  power hu hN (by unfold exponent; omega)

theorem stage_fee {u N : ℕ} (hu : u ≤ N) (hN : 0 < N) :
    B.A * u^B.b ≤ B.A * N^exponent P B :=
  Orbits.scale hu hN (by unfold exponent; omega)

theorem step_fee {N : ℕ} (hN : 0 < N) :
    let x := N^exponent P B
    1 + (1+1+(1+P.A (30+(deg+4)+30)*x+(1+B.A*x+marker.A*x))) ≤ levelWork P B N := by
  have hx : 0 < N^exponent P B := Nat.pow_pos hN
  simp only [levelWork,factor,Nat.add_mul]
  omega

theorem stop_fee {N : ℕ} (hN : 0 < N) :
    2 + (1+1+finish.A * N^exponent P B) ≤ levelWork P B N := by
  have hx : 0 < N^exponent P B := Nat.pow_pos hN
  simp only [levelWork,factor,Nat.add_mul]
  omega

theorem initial_fee {N : ℕ} (hN : 0 < N) :
    1 + marker.A * N^exponent P B ≤ levelWork P B N := by
  have hx : 0 < N^exponent P B := Nat.pow_pos hN
  simp only [levelWork,factor,Nat.add_mul]
  omega

theorem children {α β : Type} {w : Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} (f : w.FirstReplies h hf r)
    (D : Dialogue r w h hf α) (K : α → Dialogue r w h hf β) :
    cost w h hf f D ≤ cost w h hf f (D.bind K) ∧
    cost w h hf f (K (D.run f)) ≤ cost w h hf f (D.bind K) := by
  simp only [cost,Query.requests_bind,Query.localCost_bind,List.map_append,List.sum_append]
  omega

end GI.Graph.FirstPlans.Frame.Layers
