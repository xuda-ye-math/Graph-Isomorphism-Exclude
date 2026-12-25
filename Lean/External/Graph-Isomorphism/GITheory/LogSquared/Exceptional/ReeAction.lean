module

public import GITheory.LogSquared.Exceptional.ReeNodes

@[expose] public section

/-!
# The pair stabilizer in the large Ree group
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

namespace Ree
open GI.Wilson
variable {F : Type} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}
    (hτ : Twist τ) (hq : 4 ≤ Nat.card F)

include hq in
theorem system : System (datum hτ) (pair (Wilson.positive hτ) (H τ)) := by
  let _ := finite (group τ)
  let _ : IsMulCommutative (datum hτ).H := H_abelian τ
  have hu : ∀ a : pair (Wilson.positive hτ) (H τ),
      (Wilson.positive hτ).map a.val.toMonoidHom = Wilson.positive hτ :=
    fun a => ((mem_pair _ _ _).mp a.property).1
  have ht : ∀ a : pair (Wilson.positive hτ) (H τ), (H τ).map a.val.toMonoidHom = H τ :=
    fun a => ((mem_pair _ _ _).mp a.property).2
  refine ⟨(rootData hτ).permutes_of_sides (fun i => i.val < 8)
    (positive_side hτ hq) (negative_side hτ hq) hu (opposite_preserved hτ hq) ht,
    injective hτ hq,walls_of_laws _ (bruhat_laws hτ),datum_separated hτ,hu,?_,ht,descent hτ⟩
  have hc : Nat.Coprime (Nat.card (Wilson.positive hτ)) (Nat.card (H τ)) := by
    obtain ⟨k,hk⟩ := (positive_isPGroup hτ).exists_card_eq
    rw [hk]
    exact (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two (torus_coprime τ)).symm
  exact torus_normalizer (datum hτ) (bruhat_laws hτ) (positive_fixed hτ hq) hc
    (datum_separated hτ) ((datum hτ).cells (bruhat_laws hτ) (datum_generated hτ))

def restrictData {G I J : Type*} [Group G] {L : Subgroup G} {Y : I → Subgroup G}
    (w : RootData L Y τ) (f : J → I) : RootData L (fun j => Y (f j)) τ where
  twist := w.twist
  x j := w.x (f j)
  mul j := w.mul (f j)
  first j := w.first (f j)
  mem j := w.mem (f j)
  χ j := w.χ (f j)
  scale j := w.scale (f j)
  onto j := w.onto (f j)

include hτ hq in
theorem solvable : Group.IsSolvable (Simple.Outer (group τ)) := by
  let s := system hτ hq
  have : Finite (datum hτ).simple := Set.finite_coe_iff.mpr (Set.toFinite _)
  have hpair : Group.IsSolvable (pair (Wilson.positive hτ) (H τ)) := by
    apply s.solvable (small hτ)
    apply (Group.isSolvable_def _).mpr
    let A := pair (Wilson.positive hτ) (H τ)
    let ρ := A.subtype.comp s.action.ker.subtype
    exact ⟨3,(restrictData (rootData hτ) (signed (datum hτ))).derived_three ρ
      s.fixed (fun a => s.torus a.val)
      (A.subtype_injective.comp s.action.ker.subtype_injective)
      (signed_generate _ (datum_generated hτ))⟩
  exact Group.isSolvable_of_surjective (pair_onto hτ)

end Ree

end GI.LogSquared.Exceptional
end

