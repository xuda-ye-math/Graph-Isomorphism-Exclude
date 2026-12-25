module

public import GIReduce.Bound.LogSquared.Central.Kernel
public import GIReduce.Vector.Affine.Principal.Abelian
public import GIReduce.Vector.Affine.Cuts.Select

@[expose] public section

/-!
# Replacing the regular action on an abelian projective layer

Both equality tests use the existing coordinates. The new action
has the same kernel as the old one and degree at most the sixth
power of the module dimension.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Affine

def equality {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [Finite V]
    (a : Coordinates F V) : DecidableEq (V ≃ₗ[F] V) :=
  let _ := a.endomorphisms.decEq
  fun f g => decidable_of_iff (f.toLinearMap = g.toLinearMap)
    ⟨fun h => LinearEquiv.ext fun x => LinearMap.congr_fun h x,fun h => h ▸ rfl⟩

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] {K : N.NormalNode}
    (u : N.AbelianLayer K) (he : IsField (N.action.intertwiners ⊤))

def abelian : {q : N.LayerMap u.upper.group // q.size ≤ N.dimension^6} := by
  let _ := equality N.coords
  have : Finite (Module.End (ZMod p) N.V) :=
    Finite.of_injective (fun T : Module.End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  let _ := equality N.opData
  let l := asMembers _ _ u.upper.generated
  have hl := asMembers_generated _ _ u.upper.generated
  have hm := (u.size he).trans (N.action.slotDegree_le _)
  rw [← N.dimension_eq] at hm
  let R := roster N.action u.upper.group N.gens _ l he N.generated hm
  refine ⟨⟨R.points.length,R.action.toPerm,kernel _ _ _ _ _ he N.generated hl hm⟩,?_⟩
  exact (point_bound N.action _ N.gens _ l he hl hm).trans_eq (pow_mul N.dimension 2 3).symm

theorem same_kernel :
    (abelian u he).val.map.ker = (u.quotient he).map.ker :=
  (abelian u he).val.exact.trans (u.quotient he).exact.symm

end GI.LogSquared.Central
