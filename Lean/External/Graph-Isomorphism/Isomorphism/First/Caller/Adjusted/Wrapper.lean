module

public import Isomorphism.First.Caller.Adjusted.Frame

@[expose] public section

/-!
# Composing the stabilizer service with the original residual interface

The saved packet and the compact reply both fit in powers of the
original local charge. No copy is made of the request trace and
the inner block executes only once.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.AdjustedBlock

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {d a deg k : ℕ} {r : Rates} {M : Orbits.Services r a}
    {w : Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) a)

theorem answer_size {N : ℕ} (hn : (Orbits.bits w h hf).length+2 ≤ N)
    (z : Answer x.acting) (hz : Compact w.p z) : (answer x z).length ≤ N^7 := by
  have e := Orbits.wire_size hn (x.scope.send z) (x.scope.send_compact hz)
  rw [Orbits.wire, x.scope.send_project] at e
  exact e

theorem back_size {N : ℕ} (hn : (Orbits.bits w h hf).length+2 ≤ N)
    (hw : (adjustInput x).length+2 ≤ N) (z : Answer x.acting) (hz : Compact w.p z) :
    (backInput x z).length+2 ≤ N^8 := by
  have ha := answer_size x hn z hz
  have he := Size.add (show 2 ≤ N by omega) (hw.trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)) ha
  change (adjustInput x ++ answer x z).length + 2 ≤ _
  rw [List.length_append, Nat.add_right_comm]
  exact he

variable (B : AdjustedBlock deg k M)

def exponent := max (8*adjust.b) (max B.b 1)

def factor := 40 + 2*adjust.A (43+deg+30) + B.A

theorem price {N m u : ℕ} (hn : 2 ≤ N) (hm : m+2 ≤ N) (hu : u+2 ≤ N^8) :
    let C := adjust.A (43+deg+30)
    1 + (1+(18*m+5) + C*(m+2)^adjust.b) +
      (1+B.A*N^B.b + (1+(5*m+1) + C*(u+2)^adjust.b)) ≤
      B.factor * N^B.exponent := by
  intro C
  have hb : 8*adjust.b ≤ B.exponent := le_max_left _ _
  have he : max B.b 1 ≤ B.exponent := le_max_right _ _
  have hn' : 0 < N := by omega
  have hp : N ≤ N^B.exponent := Nat.le_self_pow (by omega) _
  have ha : C*(m+2)^adjust.b ≤ C*N^B.exponent := Orbits.scale hm hn' (by omega)
  have hc : C*(u+2)^adjust.b ≤ C*N^B.exponent := by
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.pow_le_pow_right hn' hb)
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hu _
  have hd : B.A*N^B.b ≤ B.A*N^B.exponent := Orbits.scale le_rfl hn' (by omega)
  change _ ≤ (40+2*C+B.A)*N^B.exponent
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

def residual : ResidualBlock deg k M where
  code := program deg B.code
  A := B.factor
  b := B.exponent
  run := by
    intro d hd w h hf f hv x hx R D raw s hr hw
    let N := longCost a w h hf f D raw
    have hn : (Orbits.bits w h hf).length+2 ≤ N := by unfold N longCost Orbits.cost; omega
    have hm : (adjustInput x).length+2 ≤ N := by
      change raw.length+2 ≤ N
      unfold N longCost Orbits.cost
      omega
    have step := enter_run hr x hx hw
    obtain ⟨hl,hb,hs⟩ := inside hr (adjustInput x) (adjustOutput x)
    obtain ⟨z,hz,he,mid⟩ := B.run d hd w h hf f hv x hx _ hl hb hs (State.set_here ..)
    rw [State.set_set] at mid
    have exit := leave_run hr x z
    rw [he] at exit
    apply (LocalRun.after step (mid.before exit)).mono
    exact B.price (N := N) (by omega) hm (back_size x hn hm z hz)

theorem residual_code : B.residual.code = program deg B.code := rfl

end GI.Graph.FirstPlans.Frame.Layers.AdjustedBlock
