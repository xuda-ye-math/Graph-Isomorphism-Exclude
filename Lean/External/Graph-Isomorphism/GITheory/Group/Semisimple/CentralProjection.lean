module

public import GITheory.Group.Semisimple.Lift
public import GITheory.Group.Linear.CentralAutomorphisms

@[expose] public section

/-!
# Perfect subgroups above a central kernel

For a perfect subgroup, containment can be tested in the central
quotient. Automorphisms of a perfect group also inject into those of
its central quotient. Both assertions use equality of commutators.
-/

namespace GI

open Subgroup
open scoped commutatorElement

namespace CentralProjection

variable {G Q : Type*} [Group G] [Group Q] (p : G →* Q)
    (hz : p.ker ≤ center G)

theorem commutator_shift (x y z : G) (hc : z ∈ center G) : ⁅x*z,y⁆ = ⁅x,y⁆ := by
  rw [commutatorElement_def,commutatorElement_def,mul_inv_rev,mul_assoc x z y,
    ← mem_center_iff.mp hc y, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]

include hz

theorem commutator_eq_left {x x' : G} (h : p x = p x') (y : G) : ⁅x,y⁆ = ⁅x',y⁆ := by
  have hc : x'⁻¹ * x ∈ center G :=
    hz (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,h,inv_mul_cancel]))
  simpa using commutator_shift x' y _ hc

theorem commutator_eq {x x' y y' : G} (hx : p x = p x') (hy : p y = p y') :
    ⁅x,y⁆ = ⁅x',y'⁆ := by
  rw [commutator_eq_left p hz hx,← commutatorElement_inv,commutator_eq_left p hz hy,
    commutatorElement_inv]

theorem perfect_le {A B : Subgroup G} [Group.IsPerfect A] (hle : A.map p ≤ B.map p) :
    A ≤ B := by
  rw [← commutator_eq_self (H := A)]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨x',hx',he⟩ := hle (mem_map_of_mem p hx)
  obtain ⟨y',hy',hf⟩ := hle (mem_map_of_mem p hy)
  rw [commutator_eq p hz he.symm hf.symm]
  exact commutator_le_self B (commutator_mem_commutator hx' hy')

theorem automorphism_ext [Group.IsPerfect G] {e f : MulAut G}
    (h : ∀ x, p (e x) = p (f x)) : e = f := by
  let L := e.toMonoidHom.eqLocus f.toMonoidHom
  have hle : commutator G ≤ L := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change e ⁅x,y⁆ = f ⁅x,y⁆
    rw [map_commutatorElement,map_commutatorElement,commutator_eq p hz (h x) (h y)]
  rw [Group.IsPerfect.commutator_eq_top] at hle
  exact MulEquiv.ext fun x => hle (mem_top x)

omit hz in
theorem project_injective (G : Type*) [Group G] [Group.IsPerfect G] :
    Function.Injective (Linear.Aut.project G) := by
  intro e f he
  apply automorphism_ext (QuotientGroup.mk' (center G)) (by rw [QuotientGroup.ker_mk'])
  intro x
  exact DFunLike.congr_fun he (x : G ⧸ center G)

end CentralProjection

namespace RadicalFree.Lift

variable {C Q T : Type*} [Group C] [Group Q] [Group T]
    {p : C →* Q} {f : T →* Q} (D : Lift p f)

theorem mapped : D.L.map p = f.range := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(D.agrees ⟨x,hx⟩).symm⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨x,rfl⟩ := D.onto t
    exact ⟨x,x.property,D.agrees x⟩

theorem kernel_center [IsSimpleGroup T] [Group.IsPerfect T] (hz : p.ker ≤ center C) :
    D.proj.ker = center D.L := by
  apply le_antisymm
  · intro x hx
    have hc : x.val ∈ center C := hz (MonoidHom.mem_ker.mpr (by
      rw [D.agrees,MonoidHom.mem_ker.mp hx,map_one]))
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp hc y.val)
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply mem_bot.mp
  rw [← Simple.center_bot (T := T)]
  apply mem_center_iff.mpr
  intro y
  obtain ⟨z,rfl⟩ := D.onto y
  rw [← map_mul,← map_mul,mem_center_iff.mp hx z]

theorem aut_card [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] (hz : p.ker ≤ center C) :
    Nat.card (MulAut D.L) ≤ Nat.card (MulAut T) := by
  let e : (D.L ⧸ center D.L) ≃* T :=
    (QuotientGroup.congr _ _ (MulEquiv.refl D.L) (by
      rw [D.kernel_center hz]
      exact Subgroup.map_id _)).trans (QuotientGroup.quotientKerEquivOfSurjective D.proj D.onto)
  exact Nat.card_le_card_of_injective _
    ((MulAut.congr e).injective.comp (CentralProjection.project_injective D.L))

end RadicalFree.Lift
end GI
