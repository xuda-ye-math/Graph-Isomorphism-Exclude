module

public import GITheory.Vector.Affine.Principal.Scalar
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Cyclicity of a scalar image

Evaluation at a nonzero vector is injective on the commutant field.
Consequently the entire induced action on the line embeds in its unit
group, even when the permutation group above it is nonsolvable.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

variable {n : ℕ} (b : Basis (Fin n) F ρ.operators) (v : V)
  (S : Subgroup G) (h : ∀ g ∈ S, ρ.act g v ∈ ρ.line b v)
  (hc : IsField (ρ.commutant b)) (hv : v ≠ 0)

include hc hv in
theorem scalar_unique {T U : ρ.commutant b} (he : T.val v = U.val v) : T = U := by
  let _ := hc.toField
  by_contra hn
  have hzero : (T-U).val v = 0 := sub_eq_zero.mpr he
  have hx := congrArg (fun a : ρ.commutant b => a.val v)
    (inv_mul_cancel₀ (sub_ne_zero.mpr hn))
  change (T-U)⁻¹.val ((T-U).val v) = v at hx
  rw [hzero,map_zero] at hx
  exact hv hx.symm

include hc hv in
theorem onLine_cyclic [Finite V] : IsCyclic (ρ.onLine b v S h).left.range := by
  let _ := hc.toField
  have : Finite (End F V) :=
    Finite.of_injective (fun T : End F V => (T : V → V)) LinearMap.coe_injective
  let A := (ρ.onLine b v S h).left.range
  have ex (g : A) : ∃ T : ρ.commutant b,
      ∀ z : ρ.line b v, (g.val z).val = T.val z.val := by
    obtain ⟨x,hx⟩ := g.property
    rw [← hx]
    exact ρ.acts_as_scalar b v S h hc x⁻¹
  choose t ht using ex
  let z : ρ.line b v := ⟨v,ρ.mem_line b v⟩
  let f : A →* ρ.commutant b := {
    toFun := t
    map_one' := ρ.scalar_unique b v hc hv (ht 1 z).symm
    map_mul' := fun g k => ρ.scalar_unique b v hc hv
      (((ht (g*k) z).symm.trans (ht g (k.val z))).trans (congrArg (t g).val (ht k z))) }
  refine isCyclic_of_injective f.toHomUnits ?_
  intro g k e
  have he : t g = t k := congrArg Units.val e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  exact Subtype.ext ((ht g y).trans ((congrArg (fun a : ρ.commutant b => a.val y.val) he).trans
    (ht k y).symm))

theorem onLine_stabilizer (g : S) :
    (∀ z, (ρ.onLine b v S h).act g z = z) ↔ ρ.act g.val v = v := by
  refine ⟨fun he => congrArg Subtype.val (he ⟨v,ρ.mem_line b v⟩),?_⟩
  intro he z
  obtain ⟨T,ht⟩ := LinearMap.mem_range.mp z.property
  change T.val v = z.val at ht
  apply Subtype.ext
  change ρ.act g.val z.val = z.val
  rw [← ht,ρ.commute_at b,he]

end GI.FiniteAlgebra.LinearRight
