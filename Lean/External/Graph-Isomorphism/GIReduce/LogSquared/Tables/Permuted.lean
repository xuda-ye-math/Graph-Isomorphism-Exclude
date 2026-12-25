module

public import GIReduce.LogSquared.Tables.Narrow

@[expose] public section

/-!
# Permuted copies of a listed simple factor

All group and orbit data are computed from the actions and the original
lists. Only refinements at genuinely wide tagged fibers are required.
The small-order case has no such additional input.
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

variable {μ : G →* L} {s d b B E w : ℕ} (R : Numbered b s G)
    {I : Interface d} (hg : Port I B μ) (rels : List G) (hrels : listGroup rels = μ.ker)
    (main : CFSG) (h : F.Copies ρ T) (ha : ¬ Simple.NaturalAlternating T)
    (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)
    (hb : 1 ≤ B) (he : n ≤ E) (hw : CFSG.Scale.outerPower+1 ≤ w)
    (trees : F.LargeTrees ρ B E) (c : Cells G n) (f : Reply I)

def matchPower : Solver I (Answer G) :=
  F.listed ρ (F.power_width ρ h hn ht) ht hf hr
    (F.install ρ R main (F.genuine ρ h ha) hb he hw trees) R hg rels hrels c

theorem power_rate {a e : ℕ} (hl : E ≤ (n+2)^a) (hd : B ≤ (d+2)^e)
    (hc : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := F.matchPower ρ R hg rels hrels main h ha hn ht hf hr hb he hw trees c
    Budget ((d+2)^e) s ((n+2)^(routePower a w)) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches ρ (entries c))) :=
  F.listed_rate ρ (F.power_width ρ h hn ht) ht hf hr
    (F.install ρ R main (F.genuine ρ h ha) hb he hw trees) R hg rels hrels c f
    hl le_rfl hb hd hc hs

theorem cheap_rate {e : ℕ} (hd : B ≤ (d+2)^e) (small : min n (Nat.card T) ≤ B)
    (hc : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := F.matchPower ρ R hg rels hrels main h ha hn ht hf hr hb (le_refl n) hw
      (F.cheapTrees ρ h ha small) c
    Budget ((d+2)^e) s ((n+2)^(routePower 1 w)) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches ρ (entries c))) :=
  F.power_rate ρ R hg rels hrels main h ha hn ht hf hr hb le_rfl hw _ c f
    (Tables.Size.one (Nat.le_add_right n 2)) hd hc hs

end Parts
end Flags
end GI.LogSquared.Star
