module

public import GIReduce.LogSquared.Tables.PowerComplete

@[expose] public section

/-!
# A trace bound without any hypothesis on adaptive cell values

The branch count and compactness of the reply only use the route.
Compatibility is needed later for interpreting the answer.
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

variable {μ : G →* L} {B E W : ℕ} (hk : 2^k ≤ n)
    (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)

variable (S : F.Sites ρ B E W) {s d b : ℕ} (R : Numbered b s G)
    {I : Interface d} (hg : Port I B μ) (rels : List G) (hrels : listGroup rels = μ.ker)
    (c : Cells G n) (f : Reply I)


theorem listed_trace {a w e : ℕ} (he : E ≤ (n+2)^a) (hw : W ≤ (n+2)^w)
    (hb : 1 ≤ B) (hd : B ≤ (d+2)^e) :
    let x := F.listed ρ hk ht hf hr S R hg rels hrels c
    Budget ((d+2)^e) s ((n+2)^(routePower a w)) f x ∧ Compact s (x.run f) := by
  have h := follow_budget R hg rels hrels (F.route ρ hk ht hf hr S) (leaves (F.bottom ρ) c) f hb
  refine ⟨⟨h.1.trans (route_count hk le_rfl he hw),?_⟩,follow_size R hg rels hrels
    (F.route ρ hk ht hf hr S) _ f⟩
  intro x hx
  exact I.mono hd (h.2 x hx)


end Parts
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



theorem catalogue_trace :
    let x := F.cataloguePower ρ R hg main h ha hf hr rels hrels hn ht hw he hp c
    Budget ((d+2)^e) s ((n+2)^(routePower a w)) f x ∧ Compact s (x.run f) := by
  unfold cataloguePower runPower matchPower
  exact F.listed_trace ρ _ ht hf hr _ R hg rels hrels c f le_rfl le_rfl
    (Nat.one_le_pow _ _ (Nat.succ_pos _)) le_rfl

end Parts
end Flags
end GI.LogSquared.Star
