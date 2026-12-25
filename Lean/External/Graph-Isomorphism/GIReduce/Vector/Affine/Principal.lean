module

public import GIReduce.Vector.Affine.Product
public import GITheory.Vector.Affine.Principal

@[expose] public section

/-!
# Testing whether the affine action has a fixed point

A single augmented linear system on the generators suffices.
The test returns a vector taking the original fiber to a linear
vector transporter, or certifies that no such origin exists.
-/

namespace GI.Vector.Affine.Job

open GI.FiniteAlgebra Transport RowProgram

universe u v w
variable {p d : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P d} (x : Job N)

def coboundary (N : Frame.{u,v} p P d) :
    N.V →ₗ[ZMod p] (Fin N.gens.length → N.V) :=
  LinearMap.pi (fun i => N.action.act (N.gens.get i) - LinearMap.id)

def values : Fin N.gens.length → N.V := fun i => x.f (N.gens.get i)

def origin : Option N.V :=
  N.coords.solve (product N.coords N.gens.length) (coboundary N) x.values

theorem origin_some {v : N.V} (h : x.origin = some v) (g : N.G) :
    N.action.act g v - v = x.f g := by
  have he := N.coords.solve_some _ _ _ h
  let K := (N.action.affine x.f x.cocycle).stabilizer (-v)
  have hK : listGroup N.gens ≤ K := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact (principal_iff N.action x.f x.cocycle v _).mp (congrFun he i)
  exact (principal_iff N.action x.f x.cocycle v g).mpr (hK (N.generated ▸ Subgroup.mem_top _))

theorem origin_none (h : x.origin = none) : ¬ Principal N.action x.f := by
  rintro ⟨v,hv⟩
  exact N.coords.solve_none _ _ _ h v (funext fun i => hv (N.gens.get i))

theorem linear_fiber {v : N.V} (h : x.origin = some v) :
    x.solutions = {g | N.action.act g v = x.target + v} := by
  ext g
  change x.f g = x.target ↔ _
  rw [← x.origin_some h g,sub_eq_iff_eq_add]
  rfl

def test := solve N.coords (product N.coords N.gens.length) (coboundary N) x.values

theorem test_run : x.test.run service = x.origin :=
  solve_run _ _ _ _

theorem test_units : units x.test ≤
    solveUnits N.coords.gens.length (N.gens.length * N.coords.tests.length) := by
  rw [← product_tests]
  exact solve_units _ _ _ _

end GI.Vector.Affine.Job
