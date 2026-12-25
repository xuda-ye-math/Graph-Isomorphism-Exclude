module

public import GIReduce.Bound.Ordinary.Nonprincipal.Run

@[expose] public section

/-!
# The exact preliminary trace and its bounds

Discarding the ordinary calls leaves either no question or one
normalized request. Its two list lengths are bounded independently
of the ordinary replies. Correct ordinary replies suffice for the
normalization theorem without assuming the preliminary answer.
-/

noncomputable section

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

variable (g : q.OrbitAnswers F w c)

namespace OrbitTicket

variable {F} {G : Type}

def selected : OrbitTicket F c G → Option (GI.Abelian.Preliminary.Request G)
  | .ordinary _ => none
  | .preliminary y => some y

end OrbitTicket

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def orbitTrace :=
  ((q.runNonprincipal F w hn ha hu he H T h).requests g).filterMap OrbitTicket.selected

theorem orbitTrace_eq :
    q.orbitTrace F w hn ha hu he H T h g =
      (q.orbitSecond F w (q.orbitAfter F w hn ha hu he H T h g)).requests (q.orbitNew F w g) := by
  rw [orbitTrace,q.runNonprincipal_trace,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  simp [Function.comp_def,OrbitTicket.selected]

theorem orbitTrace_mem (y : q.OrbitQuestion F w) :
    y ∈ q.orbitTrace F w hn ha hu he H T h g ↔
      OrbitTicket.preliminary y ∈ (q.runNonprincipal F w hn ha hu he H T h).requests g := by
  rw [orbitTrace,List.mem_filterMap]
  constructor
  · rintro ⟨u,hu,h⟩
    cases u with
    | ordinary => exact nomatch h
    | preliminary z => exact Option.some.inj h ▸ hu
  exact fun hy => ⟨_,hy,rfl⟩

theorem orbitTrace_count : (q.orbitTrace F w hn ha hu he H T h g).length ≤ 1 := by
  rw [q.orbitTrace_eq]
  exact q.orbitSecond_count F w _ _

theorem orbitTrace_sizes (y : q.OrbitQuestion F w) (hy : y ∈ q.orbitTrace F w hn ha hu he H T h g) :
    q.OrbitSizes F w y := by
  rw [q.orbitTrace_eq] at hy
  exact q.orbitSecond_sizes F w _ _ (q.orbitFirst_short F w hn ha hu he H T h
    (q.orbitOld F w g)) y hy

theorem orbitTrace_direct (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u, OrbitTicket.ordinary u ∈ (q.runNonprincipal F w hn ha hu he H T h).requests g →
      u.val.Good (q.orbitOld F w g u))
    (y : q.OrbitQuestion F w) (hy : y ∈ q.orbitTrace F w hn ha hu he H T h g) :
    q.OrbitDirect F w hn y := by
  rw [q.orbitTrace_eq] at hy
  exact q.orbitSecond_direct F w hn _ _ (q.runNonprincipal_first F w hn ha hu he H T h g ht hp hf)
    y hy

omit method in
theorem orbitSecond_cost (z : q.OrbitPair F w) (R : q.OrbitService F w) :
    (q.orbitSecond F w z).localCost R = 0 := by
  unfold orbitSecond orbitStage Job.Seed.orbitStep
  split <;> rfl

theorem runNonprincipal_priced (hp : T.Priced) :
    (q.runNonprincipal F w hn ha hu he H T h).localCost g ≤
      (OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure ∧
    ((q.runNonprincipal F w hn ha hu he H T h).requests g).length ≤
      (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := q.orbitFirst_priced F w hn ha hu he H T h (q.orbitOld F w g) hp
  have hl := (by decide : 2 ≤ 16).trans j.min_measure
  constructor
  · rw [runNonprincipal,Query.localCost,Query.localCost_bind,Query.reindex_cost,
      Query.reindex_cost,q.orbitSecond_cost,Nat.add_zero]
    exact (Nat.add_le_add (q.orbitCount_fee F w hn h r) hw).trans
      (Monomial.plus_eval _ _ (Scales.mk d).F_pos hl)
  rw [q.runNonprincipal_trace,List.length_append,List.length_map,List.length_map]
  refine (Nat.add_le_add hc ?_).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos hl)
  simpa only [Monomial.eval,pow_zero,mul_one] using q.orbitSecond_count F w
    (q.orbitAfter F w hn ha hu he H T h g) (q.orbitNew F w g)

end GI.Faithful.Ordinary.Elementary.Task
