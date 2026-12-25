module

public import GITheory.Group.Semisimple.Family

@[expose] public section

/-!
# The two alternatives for a radical-free central quotient
-/

namespace GI.RadicalFree

open Linear
universe u

variable {C : Type*} {Q : Type u} [Group C] [Finite C] [Group Q] [Finite Q]
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {H : Subgroup (V ≃ₗ[K] V)}

theorem linear_choice {d M c : ℕ} (bound : Simple.ComponentBound.{u} d M c)
    (hr : RadicalFree Q) (hg : GammaHat d Q) (hp : Linear.Primitive H)
    (p : C →* Q) (ho : Function.Surjective p) (hz : p.ker ≤ Subgroup.center C)
    (σ : C →* (V ≃ₗ[K] V)) (hi : Function.Injective σ)
    (hmove : ∀ g : H, ∃ (u : MulAut C) (e : MulAut Q),
      (∀ x, p (u x) = e (p x)) ∧ (∀ x, g.val * σ x * g.val⁻¹ = σ (u x))) :
    abelianOrder Q ≤ Nat.card V^(c + 2*c) ∨ Nat.card H ≤ Nat.card V * M^c := by
  let _ := Fintype.ofFinite (minima Q)
  obtain ⟨P⟩ := hr.powers
  let D := fun i : Index P => Classical.choice
    (exists_lift p ho (component P i) (component_injective P i))
  let f := fun i : Index P => σ.comp (D i).L.subtype
  let b := fun i : Index P => Nat.card (simpleType P i)
  let a := fun i : Index P => 4 * Simple.outerMax (simpleType P i)
  have hfi : ∀ i, Function.Injective (f i) := fun i => hi.comp (D i).L.subtype_injective
  have ha : Family.Active Finset.univ f := by
    intro i _ he
    have := (D i).onto.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (1 : (D i).L)
    exact hx (hfi i ((DFunLike.congr_fun he x).trans (map_one (f i)).symm))
  have hc : Family.Commuting Finset.univ f := by
    intro i _ j _ hij x y z
    have hle := (D i).commute (D j) hz (components_commute P i j hij)
    have he := Subgroup.mem_centralizer_iff.mp (hle x.property) y.val y.property
    change σ x.val (σ y.val z) = σ y.val (σ x.val z)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,he]
  have hb : ∀ i, Family.Floor (D i).L (b i) := fun i => (D i).order
  have hm : Family.Permuted Finset.univ f b H := by
    intro g i _
    obtain ⟨u,e,he,hu⟩ := hmove g
    obtain ⟨j,hj,hle⟩ := lift_transport P D hz e u he i
    exact ⟨j,Finset.mem_univ j,hj,fun x =>
      ⟨⟨u x.val,hle (Subgroup.mem_map_of_mem u.toMonoidHom x.property)⟩,hu x.val⟩⟩
  refine Or.imp_left (le_trans (hr.order P))
    (hm.choice (a := a) hp ha hc hb hfi ?_)
  intro i
  have hg₁ := GammaHat.of_injective (component P i) (component_injective P i) hg
  have hg₂ := GammaHat.of_surjective (D i).proj (D i).onto
    (GammaHat.of_injective (f i) (hfi i) Linear.gamma)
  obtain ⟨hk,hl⟩ := bound _ hg₁.simple _ hg₂.simple
  exact ⟨hk,hl.imp_right ((D i).aut_card hz).trans⟩

end GI.RadicalFree
