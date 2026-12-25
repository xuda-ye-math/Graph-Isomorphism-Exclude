module

public import GIReduce.LogSquared.Tables.Catalogue

@[expose] public section

/-!
# Permuted powers with no refinement oracle

For a wide fiber above the leaf budget in group order, the
verified scanner supplies one of four matrix presentations. The projected chain works on the actual factor. This
bound counts requests and bounds their degree, leaving local bit costs
to the implementation.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

variable {μ : G →* L} {s d b w a e : ℕ} (R : Numbered b s G)
    {I : Interface d} (hg : Port I ((d+2)^e) μ) (main : CFSG) (h : F.Copies ρ T) (ha : ¬ Simple.NaturalAlternating T)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)

variable (rels : List G) (hrels : listGroup rels = μ.ker)
    (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (hw : CFSG.Scale.outerPower+1 ≤ w)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ e) (hp : 40008 ≤ a)
    (c : Cells G n) (f : Reply I)


def catalogueTrees : F.Remaining ρ R ((d+2)^e) ((n+2)^a) := by
  intro j _ x hx _ z
  have h₁ := lt_of_le_of_lt (Nat.one_le_pow _ _ (Nat.succ_pos _)) hx
  have hd := F.embeds ρ x (F.genuine ρ h ha) hg.classBound hf hr h₁
  have hv : F.width ρ x ^ a ≤ (n+2)^a :=
    Nat.pow_le_pow_left ((F.width_le ρ x).trans (Nat.le_add_right n 2)) _
  exact Residual.verified (F.groupList ρ R x) _ (F.first ρ x) z hd
    (degree_power d ((le_max_right _ _).trans he)) hx hp hv

def cataloguePower : Solver I (Answer G) :=
  F.runPower ρ R hg main h ha hf hr rels hrels hn ht hw
    (by omega : max GI.LogSquared.Models.orderPower 16 ≤ e) (by omega : 1 ≤ a) c
    (F.catalogueTrees ρ R hg h ha hf hr he hp)

theorem catalogue_rate (hx : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := F.cataloguePower ρ R hg main h ha hf hr rels hrels hn ht hw he hp c
    Budget ((d+2)^e) s ((n+2)^(routePower a w)) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches ρ (entries c))) :=
  F.runPower_rate ρ R hg main h ha hf hr rels hrels hn ht hw (by omega) (by omega) c f
    (F.catalogueTrees ρ R hg h ha hf hr he hp) hx hs

end Parts
end Flags
end GI.LogSquared.Star
