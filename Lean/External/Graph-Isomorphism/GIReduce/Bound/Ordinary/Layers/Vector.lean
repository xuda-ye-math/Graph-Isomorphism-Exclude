module

public import GIReduce.Bound.Ordinary.Layers.Leaf

@[expose] public section

/-!
# Affine descent with a raw incoming pair coset

The premise for a local affine equation is tested on the incoming
coset. Even a failed check costs at most the same as one complete
bisection pass. The local visit count starts at zero for each pass.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

variable {d rate : ℕ} (t : TopQuestion d) {B U : Slice t.J}
    (h : B.group ≤ U.group) (leaf : AtOne (t.quotient B) (B.passage U h) rate)
    (z : t.Pairs)

def vectorRaw : t.Pairs :=
  match z.answer with
  | none => ⟨none,0⟩
  | some a =>
    if ha : t.agrees U a then
      let r := fixedRun t.pairDomain leaf a fun _ hy => ha _ hy
      ⟨r.data.answer,r.data.visits+r.audit ()⟩
    else ⟨none,0⟩

theorem vector_valid (hz : t.Valid U z) : t.Valid B (vectorRaw t h leaf z) := by
  unfold vectorRaw
  split
  · rename_i he
    intro y
    have hh := Perfect.empty_valid t (B := B) (U := U) z h hz he y
    rw [he] at hh
    exact hh
  · rename_i a he
    have hm : t.agrees U a := TopQuestion.agree_exact (t := t) ⟨z,hz⟩ he
    simp only [dite_eq_left hm]
    intro y
    apply (fixedRun_exact t.pairDomain leaf a (fun _ hy => hm _ hy) y).trans
    have hq := hz y
    rw [he] at hq
    exact ⟨fun ⟨hy,hb⟩ => ⟨(hq.mp hy).1,(hq.mp hy).2.1,hb⟩,
      fun ⟨hl,hr,hb⟩ => ⟨hq.mpr ⟨hl,hr,congrArg (Wreath.map (Fin t.q) (B.passage U h)) hb⟩,hb⟩⟩

theorem vector_short : t.ShortList (vectorRaw t h leaf z) := by
  intro y hy
  unfold vectorRaw at hy
  split at hy
  · contradiction
  split at hy
  · exact (fixedRun_length _ _ _ _ hy).trans
      ((Nat.pow_le_pow_left (show 2*t.points ≤ 4*t.points by omega) _).trans t.step_cap)
  · contradiction

theorem vector_visits : (vectorRaw t h leaf z).visits ≤ 2^(6*t.q)*(1+rate) := by
  unfold vectorRaw
  split
  · exact Nat.zero_le _
  split
  · rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (fixedRun _ _ _ _).bound ((fixedRun _ _ _ _).billed.trans
      (Nat.mul_le_mul_right _ (fixedRun _ _ _ _).bound))
  · exact Nat.zero_le _

end GI.Faithful.Ordinary.Layers
