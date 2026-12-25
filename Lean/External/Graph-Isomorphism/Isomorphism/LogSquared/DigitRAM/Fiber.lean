module

public import Isomorphism.LogSquared.CentralRAM.Ordered
public import GITheory.Algebra.Finite.Solvable.Cyclic
public import GIReduce.Bound.LogSquared.ScalarTable.Fixed

@[expose] public section

/-! # One nonzero vector determines the denominator inside the scalar kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

def probe : N.VectorPair := ⟨x.source,x.source,x.left,x.left⟩
def lifts : GeneratorCoset N.G := ⟨invisible A N.gens,1⟩

theorem kernel : (lifts A).solutions = (A.val.map.ker : Set N.G) := by
  ext g
  change g * (1 : N.G)⁻¹ ∈ listGroup (invisible A N.gens) ↔ g ∈ A.val.map.ker
  rw [invisible_eq,N.generated,top_inf_eq,inv_one,mul_one]

theorem scalar {g : N.G} (hg : g ∈ A.val.map.ker) : g ∈ N.Scalars :=
  A.val.kernel ⟨Subgroup.mem_top _,hg⟩

theorem projective : (lifts A).solutions ⊆ N.projectiveSet x.source x.source := by
  rw [kernel]
  intro g hg
  have ha : N.action.adjoint.act g = LinearMap.id :=
    LinearMap.ext ((N.action.adjoint.left_eq_one g).mp (scalar A hg))
  change (N.action.annihilator x.source).map (N.action.adjoint.act g) = _
  rw [ha,Submodule.map_id]

include hs in
theorem detects {g : N.G} (hg : g ∈ A.val.map.ker) :
    N.action.act g x.source = x.source ↔ g ∈ N.action.left.ker := by
  refine ⟨fun h => ?_,fun h => (N.action.left_eq_one _).mp h _⟩
  let _ := (N.commutant_field hs x.positive).toField
  have : Finite (Module.End (ZMod p) N.V) :=
    Finite.of_injective (fun T : Module.End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  let a : N.action.intertwiners ⊤ := ⟨N.action.act g,(N.scalar_iff _).mp (scalar A hg)⟩
  have e : a = 1 := GI.FiniteAlgebra.Solvable.evaluate_injective _ x.left h
  exact (N.action.left_eq_one _).mpr fun v => LinearMap.congr_fun (congrArg Subtype.val e) v

end GI.LogSquared.DigitRAM.Fiber
end
