module

public import GIReduce.LogSquared.Positions.TreeDualRate

@[expose] public section

/-!
# A square cutoff controls all the factors of the primitive residual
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

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {u c : ℕ}

theorem residual_bound {Q : Type} [Group Q] [Finite Q] (bound : Simple.OuterOrder.{0} c)
    (hp : Linear.Primitive H) (C : Subgroup H) [C.Normal] (p : C →* Q)
    (ho : Function.Surjective p) (hz : p.ker ≤ center C) (hr : RadicalFree Q)
    (hmove : ∀ g : H, ∃ e : MulAut Q, ∀ x : C, p (MulAut.conjNormal g x) = e (p x)) :
    Small (u^2) C → Nat.card Q ≤ Nat.card V^((2*c+2*u)+2) := by
  intro hs
  let _ := Fintype.ofFinite (minima Q)
  obtain ⟨P⟩ := hr.powers
  let D := fun i => Classical.choice (exists_lift p ho (component P i) (component_injective P i))
  let inc := fun i => C.subtype.comp (D i).L.subtype
  let σ := fun i => H.subtype.comp (inc i)
  let b := fun i => Nat.card (simpleType P i)
  have hu : ∀ i, Function.Injective (inc i) := fun i =>
    C.subtype_injective.comp (D i).L.subtype_injective
  have ha : Family.Active Finset.univ σ := by
    intro i _ he
    have := (D i).onto.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (1 : (D i).L)
    exact hx (hu i (H.subtype_injective ((DFunLike.congr_fun he x).trans (map_one (σ i)).symm)))
  have hc : Family.Commuting Finset.univ σ := by
    intro i _ j _ hne a d
    have hle := (D i).commute (D j) hz (components_commute P i j hne)
    have he := mem_centralizer_iff.mp (hle a.property) d.val d.property
    have he' := congrArg (H.subtype.comp C.subtype) he.symm
    rw [map_mul,map_mul] at he'
    exact DFunLike.congr_fun he'
  have hm : Family.Permuted Finset.univ σ b H := by
    intro g i _
    obtain ⟨e,he⟩ := hmove g
    let v : MulAut C := MulAut.conjNormal g
    obtain ⟨j,hj,hle⟩ := lift_transport P D hz e v he i
    refine ⟨j,Finset.mem_univ j,hj,?_⟩
    exact fun x => ⟨⟨v x.val,hle (mem_map_of_mem v.toMonoidHom x.property)⟩,rfl⟩
  have ho' := Family.product_card (fun i => outer_rate bound (D i) (Nat.card F))
    V Finset.univ σ ha hc
  have ht : ∏ i, b i ≤ Nat.card V ^ (2*u) :=
    component_product σ ha hc (fun i => (D i).order)
      (fun i => hs (simpleType P i) (component_section (D i)))
  apply (residual_order hr P).trans
  simp_rw [automorphism_order]
  rw [Finset.prod_mul_distrib,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul ho' ht) (permutations hm hp ha hc)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

