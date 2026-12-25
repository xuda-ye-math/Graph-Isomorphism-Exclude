module

public import GITheory.LogSquared.Classical.Ladder
public import GITheory.Group.Semisimple.CentralProjection
public import Mathlib.GroupTheory.Schreier

@[expose] public section

/-!
# Splitting arbitrary central extensions of a finite perfect group

Commutators in a central extension depend only on the two projected
elements. Schur's theorem therefore makes the derived subgroup finite.
It still projects onto the perfect group, so the finite statement
suffices even for projective actions over an algebraic closure.
-/

namespace GI.LogSquared.Classical.Twist.Data
open scoped commutatorElement

variable {G D : Type} [Group G] [Group D] [Finite G]

theorem finite_derived (p : D →* G) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center D) : Finite (commutator D) := by
  choose a ha using hp
  have h : commutatorSet D ⊆ Set.range (fun z : G × G => ⁅a z.1,a z.2⁆) := by
    intro d hd
    obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hd
    exact ⟨(p x,p y),CentralProjection.commutator_eq p hc (ha _) (ha _)⟩
  have : Finite (commutatorSet D) := Set.finite_coe_iff.mpr ((Set.finite_range _).subset h)
  infer_instance

def FiniteSections (G : Type) [Group G] : Prop :=
  ∀ {B : Type} [Group B] [Finite B] (f : B →* G), Function.Surjective f →
    f.ker ≤ Subgroup.center B → ∃ s : G →* B, ∀ g, f (s g) = g

theorem FiniteSections.upgrade [Group.IsPerfect G] (h : FiniteSections G) :
    CentralSections.{0} G := by
  intro B _ f hf hc
  have : Finite (commutator B) := finite_derived f hf hc
  let p := f.comp (commutator B).subtype
  have hp : Function.Surjective p := by
    intro g
    have hmap : (commutator B).map f = ⊤ := by
      rw [map_commutator_of_surjective hf,Group.IsPerfect.commutator_eq_top]
    obtain ⟨x,hx,he⟩ := (show g ∈ (commutator B).map f from hmap.symm ▸ Subgroup.mem_top _)
    exact ⟨⟨x,hx⟩,he⟩
  have hz : p.ker ≤ Subgroup.center (commutator B) := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hc (show x.val ∈ f.ker from hx)) y.val)
  obtain ⟨s,hs⟩ := h p hp hz
  exact ⟨(commutator B).subtype.comp s,hs⟩

end GI.LogSquared.Classical.Twist.Data
