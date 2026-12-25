module

public import Isomorphism.First.Caller.Layer.Hierarchy

@[expose] public section

/-!
# The hierarchy block at the orbit interface

One fixed loop processes all positive orbit sizes. The upper estimate
uses the original packet, the local cost and the ordered request volume
of the chosen orbit alone. It includes the final compression.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Level GI.RAM.First.Sweep GI.Tables

variable {deg k a : ℕ} {r : Rates} {M : Orbits.Services r a}
    (P : Prepare) (B : Stage deg k M)

def powerBound := exponent P B + 1
def coefficient := factor P B * 8 ^ powerBound P B

theorem final_price {n u : ℕ} (hu : 0 < u) (hn : n+1 ≤ 8*u) :
    let N := 8*u
    1 + marker.A * N^exponent P B + levelWork P B N * n ≤ coefficient P B * u^powerBound P B := by
  have he := initial_fee P B (show 0 < 8*u by omega)
  dsimp only
  refine le_trans (Nat.add_le_add_right he _) ?_
  rw [Nat.add_comm,← Nat.mul_succ]
  refine le_trans (Nat.mul_le_mul_left _ hn) ?_
  rw [levelWork,Nat.mul_assoc,← Nat.pow_succ,coefficient,Nat.mul_assoc,← Nat.mul_pow]
  exact le_rfl

def levels (hm : ∀ d hd, (M d hd).Correct) : Orbits.Levels deg k M where
  code := program deg (prep P deg) B.code
  A := coefficient P B
  b := powerBound P B
  run := by
    intro d hd w h hf f hv i D s hr hw
    let R := w.firstBase h hf
    let t := w.firstTable h hf
    let u := t.orbit R i
    let H := t.hierarchy R i
    let c := Tree.compress R u.cell
    let hn := Forest.orbit_le R t i
    let h₀ := (by decide : 1 ≤ 5).trans hd
    let Q := H.run R t h₀ (M d hd) hn c
    let C := Orbits.cost w h hf f D
    let N := 8*C
    have ht : (Orbits.bits w h hf).length+2+d ≤ C := Orbits.base_le f D
    have hN : (Orbits.bits w h hf).length+16 ≤ N := by unfold N; omega
    have hQ : cost w h hf f Q ≤ N :=
      (Orbits.charged f (u.rows^2*(t.measure R+1)*t.measure R^r.operation) Q).trans
        (show C ≤ N by unfold N; omega)
    have hs : SmallCells w.p c := Tree.compress_small R u.cell
    have hc : Compatible u.action (entries c) := by
      unfold c
      rw [Tree.compress_exact]
      exact u.compatible
    have he := walk_run P B hd w h hf f hv (hm d hd) hN s hr u.action hn
      (t.orbit_positive R i) (t.orbit_transitive R i) c hc hs hQ
    have hi := mark_run P B w h hf u.action c hn hs hN s hr hw
    have hx : u.rows+1 ≤ N :=
      (Nat.add_le_add_right hn 1).trans (dimension_bounds w h hf hN).2.2.1
    exact (LocalRun.after hi he).mono (final_price P B (show 0 < C by omega) hx)

theorem levels_code (hm : ∀ d hd, (M d hd).Correct) :
    (levels P B hm).code = program deg (prep P deg) B.code := rfl

end GI.Graph.FirstPlans.Frame.Layers
