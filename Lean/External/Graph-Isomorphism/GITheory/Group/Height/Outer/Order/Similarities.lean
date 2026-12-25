module

public import GITheory.Group.Height.Outer.Order.Abelian
public import GITheory.Group.Height.Outer.Order.Count

@[expose] public section

/-!
# Counting orthogonal semilinear similarities

Group together the maps having a common field automorphism and
multiplier. Inside each such family choose a reference map. Comparing
to the reference gives an ordinary linear isometry. Its class in the
abelianization suffices to determine the map up to a derived isometry.
-/

namespace GI.Height.OuterBudget.Quad.Full

open GI.Orthogonal GI.Simple

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

theorem compare {f g : Z ≃+ Z} {σ : RingAut F} {m : F}
    (hf : ∀ c x, f (c • x) = σ c • f x) (hg : ∀ c x, g (c • x) = σ c • g x)
    (hr : ∀ x, R (f x) = m * σ (R x)) (hs : ∀ x, R (g x) = m * σ (R x)) :
    ∃ a : group R, ∀ x, a.val (g x) = f x := by
  let u := g.symm.trans f
  have hu (x : Z) : u (g x) = f x := by simp [u]
  have hl : IsLinearMap F u := by
    refine ⟨map_add u,?_⟩
    intro c x
    obtain ⟨d,rfl⟩ := σ.surjective c
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [← hg,hu,hf,hu]
  let a := u.toEquiv.toLinearEquiv hl
  have ha : a ∈ group R := by
    apply (mem_group _ _).mpr
    intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    change R (u (g y)) = R (g y)
    rw [hu,hr,hs]
  exact ⟨⟨a,ha⟩,hu⟩

variable [Finite F]

theorem similarity_labels {X : Type*} (f : X → Z ≃+ Z)
    (h : ∀ a, ∃ σ : RingAut F, ∃ m : F, m ≠ 0 ∧
      (∀ c x, f a (c • x) = σ c • f a x) ∧ (∀ x, R (f a x) = m * σ (R x))) :
    ∃ k : X → (F × F) × Group.Abelianization (group R), ∀ a b, k a = k b →
      ∃ g ∈ ⁅group R,group R⁆, ∀ x, g (f b x) = f a x := by
  choose σ m _ hs hm using h
  obtain ⟨z,hz⟩ := OuterOrder.field_generator F
  let v (a : X) := (σ a z,m a)
  choose t ht using (Set.rangeFactorization_surjective (f := v))
  let r (a : X) := t (Set.rangeFactorization v a)
  have lift (a : X) : ∃ g : group R, ∀ x, g.val (f (r a) x) = f a x := by
    have he : v (r a) = v a := congrArg Subtype.val (ht _)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hσ : σ (r a) = σ a := hz h₁
    have hs' := hs (r a)
    have hm' := hm (r a)
    rw [hσ] at hs' hm'
    rw [h₂] at hm'
    exact compare (hs a) hs' (hm a) hm'
  choose g hg using lift
  refine ⟨fun a => (v a,Group.Abelianization.of (g a)),?_⟩
  intro a b he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have h' : r a = r b := congrArg t (Subtype.ext h₁)
  refine ⟨_,same_class h₂,fun x => ?_⟩
  rw [← hg b,← mul_apply_eq_comp,inv_mul_cancel_right,← h',hg]

theorem similarity_count [Finite Z] {G H : Type*} [Group G] [Group H]
    (hd : R.polarBilin.Nondegenerate) (p : G →* H) (f : G → Z ≃+ Z)
    (h : ∀ a, ∃ σ : RingAut F, ∃ m : F, m ≠ 0 ∧
      (∀ c x, f a (c • x) = σ c • f a x) ∧ (∀ x, R (f a x) = m * σ (R x)))
    (same : ∀ a b, ∀ g ∈ ⁅group R,group R⁆, (∀ x, g (f b x) = f a x) → p a = p b) :
    Nat.card p.range ≤ (Nat.card F)^38 := by
  let _ : Finite (group R) := Finite.of_injective (fun g : group R => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ : Finite (Group.Abelianization (group R)) := by unfold Group.Abelianization; infer_instance
  obtain ⟨k,hk⟩ := similarity_labels f h
  have hc := OuterOrder.card_range p (fun a x => k a = x) (fun _ => ⟨_,rfl⟩) (by
    intro a b x ha hb
    obtain ⟨g,hg,he⟩ := hk a b (ha.trans hb.symm)
    exact same a b g hg he)
  rw [Nat.card_prod,Nat.card_prod,← pow_two] at hc
  rw [show 38 = 2+36 by decide,pow_add]
  exact hc.trans (Nat.mul_le_mul_left _ (abelianization hd))

end GI.Height.OuterBudget.Quad.Full
