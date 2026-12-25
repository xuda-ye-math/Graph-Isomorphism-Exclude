module

public import GIReduce.Bound.Ordinary.Elementary.Plan

@[expose] public section

/-!
# The continuation after an upper equation

The lower call depends on the successful upper coset. Failed validation
and an empty answer both terminate the dialogue. All paths preserve the
dimension and work inequalities, including paths with invalid answers.
-/

namespace GI.Vector.Affine.Large.Plan

open GI.FiniteAlgebra.Transport

variable {p d k s b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d} (x : Job N) (C : N.Cut)

abbrev Next (M : Frame.{0,0} p P d) (k s b : ℕ) :=
  ∀ (a : GeneratorCoset N.G), a.generators.length ≤ Nat.card P * Nat.card P →
    ∀ h : (x.quotient C).Valid a, Plan M k s b (x.checkedResidual C a h)

variable (L : Next x C M k s b) (r : C.upper.Clipped) (f : Service M k s)

def follow : Ask M k s N.Clipped :=
  match he : r.data with
  | none => .done N.reject
  | some a =>
    if h : (x.quotient C).Valid a then
      (L a (r.short a he) h).tree.bind fun z => .done (Job.liftClipped C a z)
    else .done N.reject

theorem follow_exact (hr : (x.quotient C).Exact r)
    (hf : ∀ q ∈ (follow x C L r).requests f, q.Good (f q)) :
    x.Exact ((follow x C L r).run f) := by
  unfold Job.Exact at hr
  obtain ⟨_ | a,hs⟩ := r
  · exact (x.noQuotient C hr.symm).correct
  · have ha : a.solutions = (x.quotient C).solutions := hr
    have hm := ((x.quotient C).valid_iff a).mpr ha.le
    simp only [follow,dite_eq_left hm,Query.requests_bind,Query.requests,List.append_nil,
      Query.run_bind,Query.run] at hf ⊢
    exact x.restored_exact C a hm ha _ ((L a (hs a rfl) hm).correct f hf)

theorem follow_mass : spent ((follow x C L r).requests f) ≤ C.lower.dimension := by
  unfold follow
  split
  · exact Nat.zero_le _
  split
  · rw [Query.requests_bind]
    simp only [Query.requests,List.append_nil]
    exact (L _ _ _).mass f
  · exact Nat.zero_le _

theorem follow_work :
    (follow x C L r).localCost f + rate d s b ≤ budget d s b C.lower.dimension := by
  unfold follow
  split
  · exact (Nat.add_le_add_right (Nat.zero_le _) _).trans (two_le _)
  split
  · rw [Query.localCost_bind]
    simp only [Query.localCost,Nat.add_zero]
    exact (L _ _ _).work f
  · exact (Nat.add_le_add_right (Nat.zero_le _) _).trans (two_le _)

end GI.Vector.Affine.Large.Plan
