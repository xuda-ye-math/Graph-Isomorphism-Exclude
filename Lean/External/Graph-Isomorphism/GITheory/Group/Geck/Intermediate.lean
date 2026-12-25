module

public import GITheory.Group.Geck.Branch
public import GITheory.Group.Chevalley.Intermediate

@[expose] public section

/-!
# Twisted subgroups between the derived and fixed groups

For a simply laced diagram with a unique trivalent vertex the
hypotheses no longer mention a particular root or even a subgroup
of Lie rank one. The cardinal contribution of the matrix field
extension is included explicitly.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

namespace Diagram
variable (D : Diagram b) {E : Type*} [Field E] (τ : E ≃+* E)
  [Fintype ι] [P.IsReduced] [Finite E]
universe u v
variable {T : Type u} [Group T] {F : Type v} [Field F] [Finite F] (δ : F →+* E)
  (hτ : ∀ a, τ (δ a) = δ a) {i : b.support} (hi : Long P i) (hd : D.base i = i)
  {e a : ℕ}

include hi hd hτ in
theorem intermediate (he : Nat.card E ≤ Nat.card F ^ e)
    {K : Subgroup (D.subgroup τ)} (hK : commutator (D.subgroup τ) ≤ K)
    (p : K →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K)
    (ha : e*(b.support.card + Nat.card ι)^2 ≤ a)
    (hs : Nat.card F < 4 → 2*(e*(b.support.card + Nat.card ι)^2) ≤ a) :
    Simple.BoundedRoot.{u,v} T a := by
  let f := (group b E).subtype.comp (D.subgroup τ).subtype
  apply Chevalley.derived_bound (Geck.cartan i E) δ (transport hi E)
    (transport_injective hi E) f
    ((group b E).subtype_injective.comp (D.subgroup τ).subtype_injective)
    _ _ hK p hp hk (dimension b E).le he ha hs
  · intro x
    rw [transport_upper]
    refine ⟨⟨⟨_,positive_mem i (δ x)⟩,?_⟩,rfl⟩
    apply (Chevalley.fixed_iff (D.twist τ) _).mpr
    rw [D.twist_positive,hd,hτ]
  · intro x
    rw [transport_lower]
    refine ⟨⟨⟨_,negative_mem i (δ x)⟩,?_⟩,rfl⟩
    apply (Chevalley.fixed_iff (D.twist τ) _).mpr
    rw [D.twist_negative,hd,hτ]

theorem standard_intermediate {p m : ℕ} [Fact p.Prime]
    (hm : 0 < m) (he : 0 < e) (hl : SimplyLaced b) (hb : ∃! j : b.support, Branch j)
    {K : Subgroup (D.standard p m e)} (hK : commutator (D.standard p m e) ≤ K)
    (q : K →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center K)
    (ha : 2*(e*(b.support.card + Nat.card ι)^2) ≤ a) :
    Simple.BoundedRoot.{u,0} T a := by
  obtain ⟨i,hi,hd⟩ := D.fixed_vertex hl hb
  obtain ⟨δ,hδ,ht⟩ := subfield p hm he
  exact D.intermediate _ δ hδ hi hd ht.le hK q hq hk (by omega) (fun _ => ha)

end Diagram
end GI.Geck
end
