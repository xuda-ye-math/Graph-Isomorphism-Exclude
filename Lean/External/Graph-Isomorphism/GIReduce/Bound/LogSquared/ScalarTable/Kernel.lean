module

public import GIReduce.Bound.LogSquared.Central.Homogeneous
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Linear
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Cover

@[expose] public section

/-!
# The linear action correlated with a short permutation image

Keep both coordinates. This avoids assuming that the small action
kills the entire linear kernel. In the joint image, the kernel of
the permutation coordinate embeds in the commutant field units.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Homogeneous.Terminal GI.Faithful
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)

abbrev paired := A.val.map.prod N.action.left.rangeRestrict
abbrev joint := (paired A).rangeRestrict
abbrev forget := (MonoidHom.fst _ _).comp (paired A).range.subtype

theorem project (g : N.G) : forget A (joint A g) = A.val.map g := rfl

theorem lifts : A.val.map.ker.map (joint A) = (forget A).ker := by
  ext x
  obtain ⟨g,rfl⟩ := (paired A).rangeRestrict_surjective x
  exact ⟨fun ⟨y,hy,he⟩ => he ▸ (show joint A y ∈ (forget A).ker from hy),
    fun h => ⟨g,h,rfl⟩⟩

theorem joint_kernel : (joint A).ker = N.action.left.ker ⊓ A.val.map.ker := by
  ext g
  rw [joint,MonoidHom.ker_rangeRestrict,MonoidHom.mem_ker]
  change (A.val.map g,N.action.left.rangeRestrict g) = ((1 : Perm A.val.size),1) ↔ _
  rw [Prod.mk.injEq,Subgroup.mem_inf,← N.action.left.ker_rangeRestrict]
  exact and_comm

abbrev Hidden := (forget A).ker

def read : Hidden A →* N.action.intertwiners ⊤ where
  toFun x := ⟨x.val.val.2.val.toLinearMap,by
    obtain ⟨g,hg⟩ := (paired A).rangeRestrict_surjective x.val
    have hp : g ∈ A.val.map.ker := by
      change forget A (joint A g) = 1
      rw [show joint A g = _ from hg]
      exact x.property
    have ht : g ∈ N.Scalars := A.val.kernel ⟨Subgroup.mem_top _,hp⟩
    rw [← hg]
    exact (N.scalar_iff _).mp (N.Scalars.inv_mem ht)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem faithful : Function.Injective (read A) := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext ((show x.val.val.1 = 1 from x.property).trans
    (show y.val.val.1 = 1 from y.property).symm)
    (Subtype.ext (LinearEquiv.ext fun v => LinearMap.congr_fun (congrArg Subtype.val e) v))

theorem cyclic (hs : N.action.Simple) (hn : 0 < N.dimension) : IsCyclic (Hidden A) := by
  let _ := (N.commutant_field hs hn).toField
  have : Finite (Module.End (ZMod p) N.V) :=
    Finite.of_injective (fun T : Module.End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  exact isCyclic_of_injective (read A).toHomUnits fun _ _ e => faithful A (congrArg Units.val e)

end GI.LogSquared.ScalarTable
