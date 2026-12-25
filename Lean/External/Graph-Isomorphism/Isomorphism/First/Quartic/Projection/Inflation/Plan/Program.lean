module

public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Build
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Bounds
public import GIMachine.First.Quartic.Projection.Inflation.Listed.Domain
public import GIMachine.First.Layer.Mark

@[expose] public section

/-!
# Compilation of the normal generator plan

The cap already in the packet multiplied by the twenty-fifth power
of the input bound is the threshold used in the normal walk. The
program reads register zero and preserves all other registers. Its
price is a fixed power of the quartic capacity.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open Formula First GI.Faithful GI.Faithful.Layer GI.Tables
open GI.Quartic.Inflation (capacity enough)

namespace Plan

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem output_word (h : Word Γ (fun a => capped (N a) (t a))) :
    Word Γ (fun a => plan (Inflated.Chain.build (allowance (d a) (N a))
      (Slice.start (t a).J) le_rfl)) := by
  obtain ⟨hc,hp⟩ := parse_capped (N := N) (t := t) h
  obtain ⟨hn,q⟩ := parse_project (N := N) (t := t) hp
  exact build_word (J := fun a => (t a).J) ⟨q.degree, q.gens⟩
    (Marked.allowance hc hn) q.rels

def input (x : Job) := capped x.N x.t

def output (x : Job) :=
  plan (Inflated.Chain.build (allowance x.d x.N) (Slice.start x.t.J) le_rfl)

def routine : Level.Routine input output :=
  Level.compile (output_word (d := Job.d) (N := Job.N) (t := Job.t) (Restrict.input input))

theorem run (k i d : ℕ) (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondPowers i N t)
    (s : State) (hs : Clean k s) :
    RunsTo (routine.code (k+3)) (s.set 0 (capped N t))
      (s.set 0 (plan (Inflated.Chain.build (allowance d N) (Slice.start t.J) le_rfl)))
      (routine.A * (capacity d i N)^(3*routine.b)) := by
  have hh : high (k+3) (s.set 0 (capped N t)) :=
    fun j hj => (s.set_other (by omega : j ≠ 0) _).trans (hs j (.inr (by omega)))
  have r := routine.run (k+3) ⟨d,N,t⟩ _ hh (State.set_here ..)
  rw [State.set_set] at r
  have hC : 16 ≤ capacity d i N := enough i (t.min_measure.trans h.1.1.1.1)
  have hp : (capped N t).length + 1 ≤ (capacity d i N)^3 :=
    Size.plus (by omega) (capped_bound hd h) (Size.one (by omega : 1 ≤ capacity d i N))
  apply r.mono
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

end Plan

def planProgram (k i : ℕ) : PlanProgram k i where
  code := Plan.routine.code (k+3)
  C := Plan.routine.A
  b := 3*Plan.routine.b
  run d hd N t h _ s _ hs := Plan.run k i d hd N t h s hs

end GI.RAM.QuarticProjection.Inflation
