module

public import GIReduce.Bound.Ordinary.Elementary.LastOrbit
public import GIReduce.Bound.Ordinary.Elementary.LayerFaithful
public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# Joint detection of independent slots on a single orbit

An element fixing a nonzero invariant subspace acts trivially by
conjugation on each simple slot algebra. Its image in each simple
quotient is therefore central. The final nonzero subspace of the
orbit filtration detects all quotient coordinates simultaneously.
-/

namespace GI.Vector.Source.Independent

open GI.FiniteAlgebra GI.Vector.Affine

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {T : I → Type} [∀ i, Group (T i)]
    (B : Independent ρ T) (W : Submodule F V)
    (hn : W ≠ ⊥) (hw : StableOn ρ B.D W) (g : B.D)
    (hg : ∀ v ∈ W, ρ.act g.val v = v)

include hw hg in
theorem commutes (u : B.D) (w : V) (h : w ∈ W) :
    ρ.left (g.val⁻¹ * u.val * g.val) w = ρ.left u.val w := by
  have he : ρ.left g.val w = w := by
    rw [ρ.left_apply]
    exact (congrArg (ρ.act g.val⁻¹) (hg w h).symm).trans (ρ.vectors.act_inv w g.val)
  rw [map_mul,map_mul,mul_apply_eq_comp,he,mul_apply_eq_comp,
    ρ.left_apply,inv_inv]
  exact hg _ (hw _ (B.D.inv_mem u.property) w h)

include hn hw hg in
theorem central (i : I) : B.f g i ∈ Subgroup.center (T i) := by
  apply Subgroup.mem_center_iff.mpr
  intro t
  obtain ⟨u,rfl⟩ := B.hits i t
  obtain ⟨v,hv,hf⟩ := B.conjugates i g u
  have he : ρ.left v.val = ρ.left u.val := by
    apply layer_faithful ρ W (B.simple i) hn (hw.mono (B.below i))
    rw [hv]
    exact B.commutes W hw g hg (Subgroup.inclusion (B.below i) u)
  rw [B.detects i v u he, mul_assoc] at hf
  exact (eq_inv_mul_iff_mul_eq.mp hf).symm

variable [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

include hn hw hg in
theorem trivial : B.f g = 1 := by
  funext i
  have h := B.central W hn hw g hg i
  rw [GI.Simple.center_bot,Subgroup.mem_bot] at h
  exact h

end GI.Vector.Source.Independent

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H G V X I : Type} [Group H] [Group G]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) G V}
    (S : Origin H ρ) (π : H →* Equiv.Perm X)
    {T : I → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (B : Independent ρ T)

theorem slots [Finite X] [Nontrivial V] (hπ : Function.Injective π) :
    ∃ x, ((S.subgroup B.D).atPoint π x).ker ≤ (B.f.comp (S.subgroup B.D).target).ker :=
  S.one_orbit_subgroup π hπ B.D B.f (fun W hn hw g hg => B.trivial W hn hw g hg)

end GI.Vector.Source.Origin
