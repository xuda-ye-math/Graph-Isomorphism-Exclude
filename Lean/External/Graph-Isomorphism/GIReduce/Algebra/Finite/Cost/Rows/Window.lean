module

public import GIReduce.Algebra.Finite.Cost.Rows.Carries
public import GIReduce.Algebra.Finite.Subspace.Lift

@[expose] public section

/-!
# Computing the subspace of equivalent lifts

A constraint tests whether T sends the upper endpoint into the lower
endpoint. Its coordinate program projects to the upper endpoint,
applies T and reduces modulo the lower endpoint.
-/

namespace GI.FiniteAlgebra.RowProgram

open Module Dispatch

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (a : Coordinates K V) (rs ls : List V)

def windowProbe (z : V × (V →ₗ[K] K)) (T : End K V) : Plan K V K :=
  (normalize rs z.1 a.tests).bind fun v =>
  .ask (.sub z.1 v) fun u =>
  .ask (.apply T u.down) fun y =>
    observe a ls z.2 y.down

def windowEquation (z : V × (V →ₗ[K] K)) (T : End K V) :=
  z.2 (constraint a rs ls T z.1)

def windowProbeUnits (r l t : ℕ) :=
  (7*r+9)*t + observationUnits l t + 2

theorem windowProbe_spec (z : V × (V →ₗ[K] K)) (T : End K V) :
    (windowProbe a rs ls z T).run service = windowEquation a rs ls z T ∧
    units (windowProbe a rs ls z T) ≤ windowProbeUnits rs.length ls.length a.tests.length := by
  rw [windowProbe,Query.run_bind,units_bind,normalize_run]
  have h := observe_spec a ls z.2 (T (onto a rs z.1))
  refine ⟨h.1,?_⟩
  rw [windowProbeUnits,add_assoc]
  exact Nat.add_le_add (normalize_units _ _ _) (Nat.add_le_add_right h.2 2)

variable [FiniteDimensional K V]

def windows : Combined K V (End K V) (List (End K V)) :=
  right.eliminate (windowEquation a rs ls)
    (fun z T => left.forward (windowProbe a rs ls z T))
    a.endomorphisms.gens (a.gens ×ˢ a.tests)

def windowUnits (g r l t : ℕ) := (5*(t*g)+3)*(g*t)*windowProbeUnits r l t

theorem windows_spec :
    (windows a rs ls).run pair = windowRows a rs ls ∧
    ((windows a rs ls).requests pair).length ≤
      windowUnits a.gens.length rs.length ls.length a.tests.length := by
  have hs : a.endomorphisms.tests.map (fun (c : End K V →ₗ[K] K) =>
      ⇑(c.comp (constraint a rs ls))) = (a.gens ×ˢ a.tests).map (windowEquation a rs ls) := by
    unfold Coordinates.endomorphisms
    dsimp only
    rw [List.map_map]
    rfl
  rw [windowRows,hs,windowUnits,← a.end_lengths.1,← List.length_product]
  refine right.eliminate_spec (windowEquation a rs ls)
    (fun z T => left.forward (windowProbe a rs ls z T))
    a.endomorphisms.gens (a.gens ×ˢ a.tests) (Nat.succ_pos _) ?_
  intro z _ T
  rw [Port.forward_run,Port.forward_units]
  exact windowProbe_spec a rs ls z T

end GI.FiniteAlgebra.RowProgram
