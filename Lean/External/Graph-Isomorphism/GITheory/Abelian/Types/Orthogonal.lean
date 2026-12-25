module

public import GITheory.Abelian.Types.Enlarged

@[expose] public section

/-!
# Operators on orthogonal components

Linear maps out of the ambient space are determined on the component
ranges. Conversely a family of rows can be evaluated by summing the
composites with the primitive central idempotents.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

omit [H.Normal] in
theorem linear_ext [Finite V] {f g : V →ₗ[F] V}
    (he : ∀ a : Index ρ H, ∀ v ∈ part a, f v = g v) : f = g := by
  have := finite_commutant ρ H
  have hk : (⨆ a : Index ρ H, part a) ≤ (f-g).ker :=
    iSup_le fun a v hv => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (he a v hv))
  rw [parts_span] at hk
  exact LinearMap.ext fun _ => sub_eq_zero.mp (LinearMap.mem_ker.mp (hk Submodule.mem_top))

variable [Finite V]

theorem ext_components {z w : p.enlarged ρ} (ht : p.top ρ z = p.top ρ w)
    (he : ∀ a : Index ρ H, ∀ v ∈ part a,
      (p.linear ρ).act z v = (p.linear ρ).act w v) : z = w :=
  p.ext ρ ht (LinearMap.congr_fun (linear_ext ρ he))

theorem column_act (z : p.enlarged ρ) (a : Index ρ H) (x : V) :
    (column ((p.labels ρ).act a (p.top ρ z)) ((p.linear ρ).act z x)).val =
      (p.linear ρ).act z (column a x).val := by
  let q := p.top ρ z
  let f := (p.linear ρ).act z
  suffices (((p.labels ρ).act a q).val.val.comp f) = f.comp a.val.val from
    LinearMap.congr_fun this x
  apply linear_ext ρ
  intro b v hv
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases hab : a = b
  · subst b
    rw [part_fixed _ hv,part_fixed _ (p.moved_to ρ z a hv)]
  · have hn : (p.labels ρ).act a q ≠ (p.labels ρ).act b q :=
      fun h => hab (((p.labels ρ).actEquiv q).injective h)
    rw [LinearMap.mem_ker.mp (part_killed hab hv),map_zero]
    exact LinearMap.mem_ker.mp (part_killed hn (p.moved_to ρ z b hv))

variable [Fintype (Index ρ H)]

def combine (f : Index ρ H → G) : V →ₗ[F] V :=
  ∑ a, (ρ.act (f a)).comp a.val.val

omit [H.Normal] [Finite V] in
theorem combine_apply (f : Index ρ H → G) (a : Index ρ H) {v : V} (hv : v ∈ part a) :
    combine ρ f v = ρ.act (f a) v := by
  rw [combine,LinearMap.sum_apply,Finset.sum_eq_single a]
  · rw [LinearMap.comp_apply,part_fixed a hv]
  · intro b _ hba
    rw [LinearMap.comp_apply,LinearMap.mem_ker.mp (part_killed hba hv),map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end GI.Abelian.Types.Projection
