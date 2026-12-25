module

public import Isomorphism.First.Caller.Dispatch.Switch
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# A local charge for the complete cell dispatcher

The cap contributes only through the long-branch reserve. The estimate
uses the original first table, compact lower cells and the actual local
work of the chosen continuation. It is independent of the level index.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Cell

open GI.RAM GI.RAM.Formula GI.RAM.First.Stage GI.Tables

variable {deg k d a n m : ℕ} {r : Rates} {M : Orbits.Services r a}
    (A : Align) (J : Short deg k r) (L : Long deg k M)

def bank (deg : ℕ) := 30+(deg+12)

def inputBound (N : ℕ) := (N+16)^18

def rawBound (N : ℕ) := (A.A 0+1) * (inputBound N)^(A.b+1)

def fee (N : ℕ) :=
  4 + A.A (bank deg+30) * (inputBound N)^A.b +
    Split.factor J L * (N+rawBound A N)^Split.exponent J L

theorem fee_poly : Poly (fee A J L) := by
  have hi := power (Poly.input.add (Poly.const 16)) 18
  have hr := (Poly.const (A.A 0+1)).mul (power hi (A.b+1))
  have ha := (Poly.const (A.A (bank deg+30))).mul (power hi A.b)
  have he := (Poly.const (Split.factor J L)).mul
    (power (Poly.input.add hr) (Split.exponent J L))
  exact ((Poly.const 4).add ha).add he

theorem price : ∃ C e : ℕ, ∀ N, 0 < N → fee A J L N ≤ C*N^e := by
  obtain ⟨c,e,h⟩ := fee_poly A J L
  refine ⟨c*2^e,e,fun N hN => (h N).trans ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

variable (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (i j : Fin m) (c : Cells w.baseGroup n)

theorem input_length (hn : n ≤ (w.firstTable h hf).rows) (hs : SmallCells w.p c)
    {N : ℕ} (hN : (Orbits.bits w h hf).length ≤ N) :
    (alignInput (w.firstBase h hf) p i j c).length+2 ≤ inputBound N := by
  have he : 2 ≤ N+16 := by omega
  have hb := Nat.add_le_add_right hN 16
  have hp := context_length w h hf p c hn hs hb
  have ht := (dimension_bounds w h hf hb).2.2.1
  have hm := p.parent_count
  have hi : i.val+1 ≤ N+16 := by omega
  have hj : j.val+1 ≤ N+16 := by omega
  rw [alignInput,List.length_append,List.length_append,Codec.nat_length,Codec.nat_length,
    Nat.add_assoc (i.val+1) _ 2,Nat.add_assoc (j.val+1) _ 2]
  have hc : (context (w.firstBase h hf) p c).length+2 ≤ (N+16)^16 :=
    (Nat.add_le_add_left (show 2 ≤ 16 by decide) _).trans hp
  have hq := Size.plus he (Size.one hj) hc
  have hz := Size.plus he (Size.one hi) hq
  exact hz

theorem continuation_cost (f : w.FirstReplies h hf r) (u : w.baseGroup)
    (hn : n ≤ (w.firstTable h hf).rows) (hs : SmallCells w.p c)
    (z : GeneratorCoset w.baseGroup) (hz : transporter (w.firstBase h hf) σ i j = some z)
    (hu : z.rep = u) (D : Orbits.Task r w h hf) (a : ℕ) :
    let R := w.firstBase h hf
    let t := w.firstTable h hf
    let N := Orbits.cost w h hf f (.charge (Split.overhead R t p i a r) D)
    Orbits.cost w h hf f D + (alignedRaw R p i c u).length + Split.allowance R t p i a ≤
      N + rawBound A N := by
  intro R t N
  have hN : (Orbits.bits w h hf).length ≤ N := by unfold N Orbits.cost; omega
  have hl := input_length w h hf p i j c hn hs hN
  have hb : (alignedRaw R p i c u).length ≤ rawBound A N := by
    rw [← hu]
    exact (A.aligned_length R p i j c hz).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
  have he := Split.reserve_le R t p i a r
  have hq : Orbits.cost w h hf f D + Split.allowance R t p i a ≤ N := by
    simp only [N,Orbits.cost,Query.localCost,Query.requests]
    omega
  omega

end GI.Graph.FirstPlans.Frame.Layers.Cell
