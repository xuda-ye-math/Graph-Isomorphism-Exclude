module

public import GIReduce.LogSquared.Positions.TreeDualContract

@[expose] public section

/-!
# Centralizers lift through a central kernel over a perfect image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function
open scoped commutatorElement
variable {G B : Type} [Group G] [Group B] (p : B →* G)
    (hp : Surjective p) (hz : p.ker ≤ center B) (E : Subgroup G) [Group.IsPerfect E]

include hp hz in
theorem lift_centralizes (x : B) (hc : ∀ a : E, p x * a.val * (p x)⁻¹ = a.val)
    (y : B) (hy : p y ∈ E) : x*y = y*x := by
  let e := MulAut.conj x
  let L := e.toMonoidHom.eqLocus (MonoidHom.id B)
  have hL : E ≤ L.map p := by
    rw [← commutator_eq_self (H := E)]
    apply commutator_le.mpr
    intro a ha b hb
    obtain ⟨u,rfl⟩ := hp a
    obtain ⟨v,rfl⟩ := hp b
    have he (g : B) (hg : p g ∈ E) : p (e g) = p g := by
      change p (x*g*x⁻¹) = _
      rw [map_mul,map_mul,map_inv]
      exact hc ⟨_,hg⟩
    refine ⟨⁅u,v⁆,?_,map_commutatorElement p u v⟩
    change e ⁅u,v⁆ = ⁅u,v⁆
    rw [map_commutatorElement]
    exact CentralProjection.commutator_eq p hz (he u ha) (he v hb)
  obtain ⟨z,hz',he⟩ := hL hy
  have h : x*z*x⁻¹ = z := hz'
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [CentralProjection.commutator_eq p hz (rfl : p x = p x) he.symm,
    commutatorElement_def,h,mul_inv_cancel]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

