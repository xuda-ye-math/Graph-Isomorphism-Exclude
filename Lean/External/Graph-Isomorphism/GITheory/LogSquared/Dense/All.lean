module

public import GITheory.LogSquared.Dense.Full

@[expose] public section

/-!
# Propagation from one large direction space to every transvection
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
variable {G : Type} [Group G] (ρ : G →* V ≃ₗ[F] V)

def completeForms : Submodule F (Dual F V) where
  carrier := {f | Full ρ f}
  zero_mem' := Full.zero
  add_mem' := Full.add
  smul_mem' := fun c _ h => Full.smul h c

theorem universal [FiniteDimensional F V] {f : V →ₗ[F] F}
    (h : SimpleAction ρ) (hf : f ≠ 0)
    (hs : 2 * finrank F V < 3 * finrank F (directions ρ f))
    (k : V →ₗ[F] F) : Full ρ k := by
  have ha : Full ρ f := fun x hx => by rw [hyperplane h hf hs]; exact hx
  have hb : (completeForms ρ).dualCoannihilator = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    by_contra hn
    obtain ⟨g,hg⟩ := detects h hf v hn
    exact hg ((Submodule.mem_dualCoannihilator v).mp hv _ (ha.pullback g))
  have ht : completeForms ρ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := completeForms ρ),hb,Submodule.dualAnnihilator_bot]
  show k ∈ completeForms ρ
  rw [ht]
  exact Submodule.mem_top

end GI.LogSquared.Dense
