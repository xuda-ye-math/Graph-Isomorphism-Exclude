module

public import GITheory.LogSquared.Positions.UpperFixed
public import GITheory.LogSquared.Positions.Join

@[expose] public section

/-!
# Nonabelian order of every quotient killing low-movement perfect subgroups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Upper
variable {G Q I : Type} [Group G] [Group Q] [Fintype I] (A : Named G I)
    [∀ i, Finite (A.E i)] [Finite G] [Finite Q] (main : CFSG)
    {r : ℕ} (hr : 0 < r) (hw : ∀ i, A.width i ≤ r)

include main hr hw

theorem gap_quotient {p : G →* Q} (hp : Surjective p) (hg : A.Gap p r)
    (u : CompositionChain Q) : u.beta ≤ 2^(fixedRate*A.dimensions) := by
  obtain ⟨F,hF,hk⟩ := Movement.small_cover hp
  let q := p.comp F.subtype
  let B := A.onGroup F.subtype
  have : ∀ i, Finite (B.E i) := fun i => inferInstanceAs (Finite (A.E i))
  have h : B.Gap q r := A.gap_onGroup hg F.subtype q le_rfl
  obtain ⟨v⟩ := CompositionChain.exists_for F
  rw [← Supplement.beta q hF v u]
  apply B.fixed hr hw main
  intro H hH hn
  apply h H hH
  intro hl
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hn
  exact Group.IsPerfect.not_isSolvable H
    (Group.isSolvable_of_isSolvable_injective (inclusion_injective hl))

theorem fixed_quotient (K : Subgroup G) [K.Normal] (hK : A.core r ≤ K)
    (u : CompositionChain (G ⧸ K)) : u.beta ≤ 2^(fixedRate*A.dimensions) := by
  apply A.gap_quotient main hr hw (QuotientGroup.mk'_surjective K) _ u
  intro H hH hn
  rw [QuotientGroup.ker_mk'] at hn
  by_contra! h
  exact hn ((A.into_core ⟨hH,by omega⟩).trans hK)

end Named

end GI.LogSquared.Positions
end

