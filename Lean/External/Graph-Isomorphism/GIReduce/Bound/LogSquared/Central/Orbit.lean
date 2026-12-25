module

public import GITheory.Vector.Homogeneous.Quartic.Growth.Orbit.Index
public import GITheory.Vector.Affine.Principal.ProjectiveAction
public import GITheory.Vector.Affine.Principal.ScalarCyclic

@[expose] public section

/-!
# Short orbits on lifted projective elements

Keep the actual matrices. Two conjugates with equal projective image
differ by a central scalar whose order divides the projective order.
This avoids taking the regular action of the automorphism group.
-/

set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra Subgroup Module
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

theorem central (g : G) : ρ.left.rangeRestrict g ∈ center ρ.left.range ↔
    ρ.adjoint.left g = 1 := by
  rw [mem_center_iff,ρ.central_iff]
  constructor
  · intro h y
    exact congrArg Subtype.val (h (ρ.left.rangeRestrict y)).symm
  · intro h y
    obtain ⟨x,rfl⟩ := ρ.left.rangeRestrict_surjective y
    exact Subtype.ext (h x).symm

theorem cyclic [Finite V] (he : IsField (ρ.intertwiners ⊤)) :
    IsCyclic (center ρ.left.range) := by
  let _ := he.toField
  have : Finite (End F V) :=
    Finite.of_injective (fun T : End F V => (T : V → V)) LinearMap.coe_injective
  have hm (u : center ρ.left.range) : u.val.val.toLinearMap ∈ ρ.intertwiners ⊤ := by
    obtain ⟨g,hg⟩ := ρ.left.rangeRestrict_surjective u.val
    have h := (central ρ g).mp (hg.symm ▸ u.property)
    rw [← hg]
    change ρ.act g⁻¹ ∈ _
    exact (ρ.adjoint_ker _).mp (by rw [map_inv,h,inv_one])
  let f : center ρ.left.range →* ρ.intertwiners ⊤ := {
    toFun u := ⟨_,hm u⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  apply isCyclic_of_injective f.toHomUnits
  intro u v h
  have hl : u.val.val.toLinearMap = v.val.val.toLinearMap :=
    congrArg Subtype.val (congrArg Units.val h)
  exact Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => LinearMap.congr_fun hl x))

variable (J : Subgroup G)

theorem index :
    (center ρ.left.range).relIndex (J.map ρ.left.rangeRestrict) =
      Nat.card (ρ.projected J).range := by
  rw [← relIndex_comap,relIndex,← index_ker]
  congr 1
  ext g
  exact central ρ g.val

theorem orbit [Finite G] [Finite V] [J.Normal] (he : IsField (ρ.intertwiners ⊤))
    (x : J) :
    Nat.card (Set.range fun g : ρ.left.range =>
      g⁻¹ * ρ.left.rangeRestrict x.val * g) ≤ Nat.card (ρ.projected J).range ^ 2 := by
  have : Finite ρ.left.range := Finite.of_surjective _ ρ.left.rangeRestrict_surjective
  have := cyclic ρ he
  have := (inferInstance : J.Normal).map _ ρ.left.rangeRestrict_surjective
  have h := GI.Quartic.cyclic_central_orbit (center ρ.left.range) (J.map ρ.left.rangeRestrict)
    (center_le_centralizer _) _ (mem_map_of_mem _ x.property)
  rwa [centralizer_center,index_top,one_mul,index,← sq] at h

end GI.LogSquared.Central
