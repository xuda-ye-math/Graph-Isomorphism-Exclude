module

public import GIReduce.Vector.Affine.Principal.SmallLayer

@[expose] public section

/-!
# Choosing a permutation representation of a perfect layer

The numerical order determines whether to use the regular or natural
action. In the natural case, retain all inner alternating factors when
their degree exceeds a square-root threshold. Only a sign per factor
and the permutations of factors then appear in the index bound.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace PerfectLayer

open Subgroup

variable {K : N.NormalNode} (u : N.PerfectLayer K)

variable [DecidableEq P] [Nontrivial N.V] {a R : ℕ}
    (i : u.Index) (t : u.w.Natural i)
    (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)

def large (hr : R ≤ (t.n / 5)^2) : N.Advance K a R where
  layer := u.w.upper
  below := u.below
  center := u.center
  quotient := u.represent i t.letters t.letters_injective
  packet := u.keep i t
  inside := le_rfl
  hidden := by
    change (u.represent i t.letters t.letters_injective).map.ker ≤
      (Payload.even (u.w.coordinates i t.letters) (by have := t.large; omega)).invisible
    rw [LayerMap.exact]
    erw [Payload.even_hidden,u.kernel i t.letters t.letters_injective]
  listed := t.count
  limit := t.short
  slots := u.w.points.length
  kept := u.w.points.length
  positive := u.positive
  charge := u.cost he hs
  retain := u.retained i t he hs hr
  width := by
    have h := t.bounded
    refine le_trans ?_ (Nat.mul_le_mul_left u.w.points.length
      (show t.n + 1 ≤ unitWidth d a N.dimension by unfold unitWidth; omega))
    rw [mul_add,mul_one,add_comm]
    exact le_rfl
  letters := Nat.mul_le_mul_left _ t.bounded
  index := by
    change (u.represent i t.letters t.letters_injective).map.ker.index ≤ _
    rw [LayerMap.exact,u.even_card i t]
    refine (u.index_le i).trans ?_
    have hb : 2 ≤ unitBase d a R N.dimension := by unfold unitBase; omega
    have hc := (u.even_bound i t).trans (Nat.mul_le_mul_right _ hb)
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (u.factorial he hs)).trans ?_
    rw [unitFee,mul_pow,mul_pow,mul_right_comm]

def advance (h : Simple.ExceptionalAut.{0} d a) : N.Advance K a R := by
  let i := u.w.label 1
  if hm : u.w.order i ≤ Job.Seed.cap d a then
    exact u.small i (u.w.smallEmbedding i) (u.w.smallEmbedding_injective i)
      (by unfold unitWidth; omega) ((u.w.small_aut i h hm).trans (by unfold unitBase; omega)) he hs
  else
    let t := u.w.recognize i (u.w.large_order i h (lt_of_not_ge hm))
    if hr : R ≤ (t.n / 5)^2 then
      exact u.large i t he hs hr
    else
      have hc := (u.aut_bound i t).trans (Nat.factorial_le (unretained hr))
      exact { u.small i t.letters t.letters_injective
        (by unfold unitWidth; have := t.bounded; omega)
        (hc.trans (by unfold unitBase; omega)) he hs with
          listed := t.count
          limit := t.short }

end PerfectLayer
end GI.Vector.Affine.Frame
