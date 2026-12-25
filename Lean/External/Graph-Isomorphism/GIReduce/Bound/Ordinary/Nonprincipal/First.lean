module

public import GIReduce.Bound.Ordinary.Nonprincipal.Call
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Task

@[expose] public section

/-!
# The ordinary calls of a nonprincipal equation

Use the local auxiliary allowance also for the smaller table on
the actual top. Each local reply remains available for lifting the
eventual top answer. Its size is bounded on every trace.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables

variable {d a : ℕ} {j : Internal d} {c : Rules} {r : Rates}

theorem Support.top (H : Support c r a j) : Matching.Support c r Elementary.Available.extent j := by
  have hp : (Matching.packet Elementary.Available.extent).param ≤
      (Matching.packet (extent a)).param := Nat.zero_le _
  have hl : (Matching.packet Elementary.Available.extent).size ≤
      (Matching.packet (extent a)).size := le_rfl
  have hm := (by decide : 1 ≤ 16).trans j.min_measure
  constructor
  · apply le_trans _ H.bits
    rw [OrbitSolver.bits,Matching.bits,Matching.bits,Matching.packet_eval,Matching.packet_eval,
      Monomial.substitute_eval,Monomial.substitute_eval]
    apply Nat.pow_le_pow_left
    apply Monomial.mono_size
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos hp) (Nat.pow_le_pow_right hm hl)
  · apply le_trans _ H.degree
    apply le_trans _ (le_trans (Nat.le_add_left _ _)
      (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j)))
    simp only [Matching.base,Matching.logs,Monomial.substitute,Monomial.plus,Monomial.eval]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (Scales.mk d).P_pos
    exact max_le_max (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add hp hl) _)) _) le_rfl

def firstWork (r : Rates) (a : ℕ) := (totalWork r a).plus (Elementary.Available.work r)
def firstCalls (r : Rates) (a : ℕ) := (batchCalls r a).plus (Elementary.Available.calls r)

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable (hu : U.group ≤ F.kernel) (he : F.Exact) {c : Rules} {r : Rates} {a : ℕ}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (f : ∀ v : F.Request c, v.val.Reply)

abbrev OrbitPair := q.OrbitGrid F w × Tables.Answer (q.top F).range

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def orbitFirst : Query (fun v : F.Request c => v.val.Reply) (q.OrbitPair F w) :=
  (q.runOrbitEntries F w hn ha hu H T h).bind fun u =>
    (q.orbitTableCall F w hn he H.top T u).bind fun b => .done (u,b)

def OrbitExact (z : q.OrbitPair F w) : Prop :=
  (q.orbitRows F w).Exact z.1 ∧
    answers z.2 = Matches (q.orbitRows F w).action (q.orbitRows F w).projected

def OrbitShort (z : q.OrbitPair F w) : Prop :=
  (∀ i i' y, z.1 i i' = some y → y.generators.length ≤
    Nat.card (Pair (j.single hd).points) * Nat.card (Pair (j.single hd).points)) ∧ Compact F.degree z.2

omit method in
private theorem orbitShort_mk (u : q.OrbitGrid F w) (b : Tables.Answer (q.top F).range)
    (hu : ∀ i i' y, u i i' = some y → y.generators.length ≤
      Nat.card (Pair (j.single hd).points) * Nat.card (Pair (j.single hd).points))
    (hb : Compact F.degree b) : q.OrbitShort F w (u,b) := ⟨hu,hb⟩

omit method in
private theorem orbitExact_mk (u : q.OrbitGrid F w) (b : Tables.Answer (q.top F).range)
    (hu : (q.orbitRows F w).Exact u)
    (hb : answers b = Matches (q.orbitRows F w).action (q.orbitRows F w).projected) :
    q.OrbitExact F w (u,b) := ⟨hu,hb⟩

theorem orbitFirst_short : q.OrbitShort F w ((q.orbitFirst F w hn ha hu he H T h).run f) := by
  rw [orbitFirst,Query.run_bind,Query.run_bind,Query.run]
  exact orbitShort_mk q F w _ _ (q.runOrbitEntries_short F w hn ha hu H T h f)
    (q.orbitTableCall_short F w hn he H.top T ((q.runOrbitEntries F w hn ha hu H T h).run f) f)

theorem orbitFirst_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ v ∈ (q.orbitFirst F w hn ha hu he H T h).requests f, v.val.Good (f v)) :
    q.OrbitExact F w ((q.orbitFirst F w hn ha hu he H T h).run f) := by
  simp only [orbitFirst,Query.requests_bind,Query.requests,List.append_nil] at hf
  have hg := q.runOrbitEntries_exact F w hn ha hu H T h f ht hp
    (fun v hv => hf v (List.mem_append_left _ hv))
  rw [orbitFirst,Query.run_bind,Query.run_bind,Query.run]
  exact orbitExact_mk q F w _ _ hg (q.orbitTableCall_exact F w hn he H.top T
    ((q.runOrbitEntries F w hn ha hu H T h).run f) f ht hp hg
    (fun v hv => hf v (List.mem_append_right _ hv)))

theorem orbitFirst_priced (hp : T.Priced) :
    (q.orbitFirst F w hn ha hu he H T h).localCost f ≤
      (OrbitSolver.firstWork r a).eval (Scales.mk d).F j.measure ∧
    ((q.orbitFirst F w hn ha hu he H T h).requests f).length ≤
      (OrbitSolver.firstCalls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := q.runOrbitEntries_priced F w hn ha hu H T h f hp
  obtain ⟨hu',ht⟩ := q.orbitTableCall_priced F w hn he H.top T
    ((q.runOrbitEntries F w hn ha hu H T h).run f) f hp
  have hn' := (by decide : 2 ≤ 16).trans j.min_measure
  simp only [orbitFirst,Query.localCost_bind,Query.localCost,Nat.add_zero,
    Query.requests_bind,Query.requests,List.append_nil,List.length_append]
  exact ⟨(Nat.add_le_add hw hu').trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn'),
    (Nat.add_le_add hc ht).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn')⟩

end GI.Faithful.Ordinary.Elementary.Task
