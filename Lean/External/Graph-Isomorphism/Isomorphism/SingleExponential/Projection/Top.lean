module

public import Isomorphism.SingleExponential.Projection.Wide.Link
public import Isomorphism.First.Quartic.Projection.Program

@[expose] public section

/-!
# Projection on the original question

The charged ordinary call covers the longer plain packet and hence
also the construction of the leading reserve. The early tests and
affordable exhaustive branch are unchanged.
-/

noncomputable section
namespace GI.RAM.QuarticProjection.SingleExponential

open GI.Faithful GI.Quartic.Large ShortRead.Second
open GI.Faithful.Ordinary (Rules)
open GI.SingleExponential.Inflation (reserve_le ordinary_lower complete projection)
open GI.RAM.QuarticProjection.Wide (increase)

variable {main : GI.CFSG.Factors} {k e : ℕ} {c : Rules}
    {A : ∀ d, Inflated.AffineSolver d c.index}

theorem covered {d N i : ℕ} {t : TopQuestion d} (hd : 5 ≤ d) (h : SmallIndex i N t)
    (a : Inflated.AffineSolver d i) :
    GI.SingleExponential.Inflation.reserve d N ≤ (complete main hd h a e).2 := by
  have hn : GI.SingleExponential.Inflation.reserve d N ≤ GI.SingleExponential.Inflation.reserve d (N^13) :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  exact hn.trans ((reserve_le d i _).trans
    ((ordinary_lower main hd (t.plain_small h) t.plain_empty a e).trans (Nat.le_add_right _ _)))

theorem layers (O : Sweep.ProgramOnSaved main k c.index e A) :
    Nonempty (Layers k (c := c) (fun d hd => projection main hd (A d) e)) := by
  obtain ⟨p,C,b,run⟩ := pay_cap k
  let r := max b O.b
  refine ⟨⟨.seq p O.code,(1+C+O.C)*2^r,r,?_⟩⟩
  intro d hd N t h s hs hc
  let z := complete main hd h.1 (A d) e
  let n := N+2+d+z.2
  have hn : 0 < 2*n := by unfold n; omega
  have hr : GI.SingleExponential.Inflation.reserve d N ≤ z.2 := covered hd h.1 (A d)
  have pre := (run d N t s h.1.1 hs hc).mono
    (increase hn (show GI.SingleExponential.Inflation.reserve d N+2+d ≤ 2*n by unfold n; omega) (show b ≤ r from le_max_left _ _))
  have call := (O.run d hd N t h.1 s hs hc).mono
    (increase hn (show GI.SingleExponential.Inflation.reserve d N+2+d+z.2 ≤ 2*n by unfold n; omega)
      (show O.b ≤ r from le_max_right _ _))
  refine (pre.seq call).mono ?_
  change 1+C*(2*n)^r+O.C*(2*n)^r ≤ (1+C+O.C)*2^r*n^r
  rw [Nat.mul_assoc, ← Nat.mul_pow, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have := Nat.one_le_pow r _ hn
  omega

def top (V : Inflation.VectorProgram (k+1+2) c.index A)
    (C : Inflation.ChiefProgram main (k+1+2) c.index e) :
    TopProgram k (c := c) (fun d hd => projection main hd (A d) e) :=
  GI.RAM.QuarticProjection.top
    (layers (Sweep.link (Inflation.program V C)).some).some

end GI.RAM.QuarticProjection.SingleExponential
