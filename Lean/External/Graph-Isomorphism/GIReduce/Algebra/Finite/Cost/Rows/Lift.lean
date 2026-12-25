module

public import GIReduce.Algebra.Finite.Cost.Rows.Requirement

@[expose] public section

/-!
# Constructing a lift in the affine join

All coordinate probes of both operator equations are expanded into
vector operations before solving the homogeneous system. The final
scan chooses the same normalized row as the transporter.
-/

namespace GI.FiniteAlgebra.RowProgram

open Module Dispatch

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (a : Coordinates K V) (rs us : List V)

def samples : List (Bool × Sample K V) :=
  let zs := a.gens ×ˢ a.tests
  zs.map (Prod.mk false) ++ zs.map (Prod.mk true)

omit [DecidableEq K] in
theorem samples_length :
    (samples a).length = a.gens.length * a.tests.length + a.gens.length * a.tests.length := by
  simp only [samples,List.length_append,List.length_map,List.length_product]

variable [FiniteDimensional K V]

def liftRows :=
  a.endomorphisms.solutionRows a.endomorphisms.double (requirements a rs us)
    (0,constraint a (rs ++ us) us 1)

theorem liftRows_length :
    (liftRows a rs us).length = a.tests.length * a.gens.length + 1 := by
  rw [liftRows,Coordinates.solutionRows_length,a.end_lengths.1]

theorem liftRows_eq :
    liftRows a rs us = kernelRows a.endomorphisms.augmented
      ((samples a).map (equation a rs us)) := by
  simp only [liftRows,Coordinates.solutionRows,Coordinates.double,Coordinates.endomorphisms,
    samples,List.map_append,List.map_map]
  rfl

def liftKernel : Combined K V (K × End K V) (List (K × End K V)) :=
  right.eliminate (equation a rs us) (fun z x => left.forward (requirement a rs us z x))
    a.endomorphisms.augmented (samples a)

def liftKernelUnits (g r u t : ℕ) :=
  (5*(t*g+1)+3)*(g*t+g*t)*requirementUnits r u t

theorem liftKernel_spec :
    (liftKernel a rs us).run pair = liftRows a rs us ∧
    ((liftKernel a rs us).requests pair).length ≤
      liftKernelUnits a.gens.length rs.length us.length a.tests.length := by
  rw [liftRows_eq,liftKernelUnits,← samples_length,← a.end_lengths.1,← augmented_length]
  refine right.eliminate_spec (equation a rs us)
    (fun z x => left.forward (requirement a rs us z x))
    a.endomorphisms.augmented (samples a) (Nat.succ_pos _) ?_
  intro z _ x
  rw [Port.forward_run,Port.forward_units]
  exact ⟨requirement_run a rs us z x,requirement_units a rs us z x⟩

def makeLift : Combined K V (K × End K V) (End K V) :=
  (liftKernel a rs us).bind fun xs =>
    (right.forward (finish xs)).bind fun y => .done (y.getD 0)

def liftUnits (g r u t : ℕ) := liftKernelUnits g r u t + (2*(t*g+1)+2)

theorem makeLift_spec :
    (makeLift a rs us).run pair = lift a rs us ∧
    ((makeLift a rs us).requests pair).length ≤
      liftUnits a.gens.length rs.length us.length a.tests.length := by
  have h := liftKernel_spec a rs us
  rw [makeLift,Query.run_bind,Query.requests_bind,h.1,Query.run_bind,
    Port.forward_run,finish_run,Query.requests_bind,Query.requests,List.append_nil,
    List.length_append,Port.forward_units]
  refine ⟨rfl,Nat.add_le_add h.2 ?_⟩
  apply (finish_units _).trans
  rw [liftRows_length]

end GI.FiniteAlgebra.RowProgram
