module

public import GIReduce.Bound.Quartic.Luks.Price
public import GIReduce.Bound.Window.Trace

@[expose] public section

/-!
# Observing the Luks solver on the existing binary window

The solver does not read a degree parameter or a bound on primitive
sections. Termination follows from the general bound at exponent `n`.
For each input, a sharper exponent bounds the same observed trace.
-/

namespace GI.Quartic.Window

open GI.Faithful.Window
open GraphIso GraphIso.Cost GraphIso.Sims GraphIso.Solver
open GraphIso.Luks (luksBody primBounded_degree)

variable (q : Task) {c : ℕ}

/-- Use exactly the serialized input of the original full-window adapter. -/
abbrev request := solveEntry Ty.unit Ty.denote (Closed.input q)

theorem entry_spec (h : GI.Quartic.Luks.PrimBounded (listGroup q.gens) c) :
    ∃ z : AnswerData Ty.unit, RunsWithin ssCtx (luksBody Ty.unit Ty.denote) (request q) z
        (luksSimsCost q.n q.gens.length q.n c) ∧
      Bridge.Proper q z ∧ ∀ a : CosetData Ty.unit, z = some a → a.2.gens.length ≤ q.n^2 := by
  rw [← Bridge.generators_eq q] at h
  have hi : IsInvariant ((Bridge.generators q).denote q.n) ((Bridge.mask q.n).denote q.n) := by
    rw [Bridge.mask_full]
    exact isInvariant_univ _
  have he := GI.Quartic.Luks.sims_entry (xy := (Bridge.colours q, Bridge.colours q))
    h (Bridge.mask_valid _) (PermData.valid_ofPerm q.shift) (Bridge.generators_valid q) hi
  rw [show (Bridge.generators q).length = q.gens.length from List.length_map _,
    show (Bridge.mask q.n).1 = List.range q.n from rfl, List.length_range] at he
  exact he

theorem universal : GI.Quartic.Luks.PrimBounded (listGroup q.gens) q.n :=
  fun H h k φ hk _ => primBounded_degree _ H h k φ hk

theorem terminates : Bridge.Terminates ssCtx (luksBody Ty.unit Ty.denote) (request q) := by
  obtain ⟨_, hr, _⟩ := entry_spec q (universal q)
  exact Bridge.terminates _ _ _ hr

def observation := Bridge.observed ssCtx (luksBody Ty.unit Ty.denote) (request q) (terminates q)

def output := (observation q).1

def algorithm : Solver where
  run x := (Bridge.decode x (output x), Trace.cost ssCtx.B (observation x).2)

/-- The decoded answer and the cost both refer to the trace of this fixed procedure. -/
theorem observed (h : GI.Quartic.Luks.PrimBounded (listGroup q.gens) c) :
    (algorithm.run q).2 ≤ luksSimsCost q.n q.gens.length q.n c ∧
    Trace.CallsSatisfy ssCtx.Pre (observation q).2 ∧ Bridge.Proper q (output q) ∧
    ∀ a : CosetData Ty.unit, output q = some a → a.2.gens.length ≤ q.n^2 := by
  obtain ⟨z, hr, hp⟩ := entry_spec q h
  obtain ⟨he, hc, hpre⟩ := Bridge.observed_eq _ _ _ (terminates q) hr
  have ho : output q = z := he
  exact ⟨hc, hpre, ho.symm ▸ hp⟩

theorem proper : Bridge.Proper q (output q) ∧ Bridge.Short q (output q) := by
  obtain ⟨_, _, hp, hs⟩ := observed q (universal q)
  refine ⟨hp, fun a ha => (hs a ha).trans ?_⟩
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem correct : algorithm.Correct :=
  fun x => Bridge.valid x (proper x).1 (proper x).2

theorem price (h : GI.Quartic.Luks.PrimBounded (listGroup q.gens) c) (hc : 1 ≤ c) :
    (algorithm.run q).2 ≤
      6640 * (q.n + 1) ^ (3 * c + 5) + 60 * q.gens.length * (q.n + 1) ^ 2 :=
  (observed q h).1.trans (luksSimsCost_le_pow hc le_rfl)

end GI.Quartic.Window
