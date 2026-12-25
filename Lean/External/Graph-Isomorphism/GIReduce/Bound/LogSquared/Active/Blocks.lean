module

public import GIReduce.Bound.LogSquared.Active.Positions
public import GIReduce.Bound.Ordinary.Nonprincipal.Chart

@[expose] public section

/-!
# Combining the marked position actions over all orbit sums
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))
open GI.Abelian.Types
variable {Q : Type} [Group Q] (t : Projection (listGroup s) Q)

abbrev width := w.positionCount s O * z.letters.points.length

def localPerm : w.OrbitStab s O →* Equiv.Perm (Fin (width s O z)) :=
  (Wreath.disjoint (w.positionRank s O) (MonoidHom.id _)).comp (packed s O z)

theorem local_kernel : (localPerm s O z).ker = (w.orbitPerm s O).ker := by
  rw [w.orbitPerm_kernel,← packed_kernel s O z]
  exact MonoidHom.ker_comp_of_injective _ _
    (Wreath.disjoint_injective _ _ z.positive Function.injective_id)

abbrev Blocks := Wreath (Equiv.Perm (Fin (width s O z))) (w.Orbit s)

def blocks : (w.orbitMatrix s t).group →* Blocks s O z where
  toFun a := ⟨fun i => localPerm s O z (w.orbitRoute s O i ((w.orbitMatrix s t).atRow a i)),
    (w.orbitTop s t).toPerm ((w.orbitMatrix s t).outer a)⟩
  map_one' := by
    refine Wreath.ext (funext fun i => ?_) ?_
    · dsimp only
      rw [(w.orbitMatrix s t).atRow_one,w.orbitRoute_one,map_one]; rfl
    · rw [map_one,map_one]; rfl
  map_mul' a b := by
    refine Wreath.ext (funext fun i => ?_) ?_
    · rw [Wreath.mul_base]
      dsimp only
      rw [(w.orbitMatrix s t).atRow_mul,w.orbitRoute_mul,w.orbitRow_label,
        map_mul,RightAction.inv_toPerm_apply]
      rfl
    · rw [map_mul,map_mul]; rfl

theorem blocks_iff (a : (w.orbitMatrix s t).group) :
    blocks s O z t a = 1 ↔ w.orbitBlocks s O t a = 1 := by
  have h (i : w.Orbit s) :
      (blocks s O z t a).base i = 1 ↔ (w.orbitBlocks s O t a).base i = 1 := by
    let g := w.orbitRoute s O i ((w.orbitMatrix s t).atRow a i)
    change g ∈ (localPerm s O z).ker ↔ g ∈ (w.orbitPerm s O).ker
    rw [local_kernel]
  constructor
  · intro he
    have ho := congrArg Wreath.outer he
    exact Wreath.ext (funext fun i => (h i).mp (congrFun (congrArg Wreath.base he) i)) ho
  intro he
  have ho := congrArg Wreath.outer he
  exact Wreath.ext (funext fun i => (h i).mpr (congrFun (congrArg Wreath.base he) i)) ho

end GI.LogSquared.Affine.Marker
end
