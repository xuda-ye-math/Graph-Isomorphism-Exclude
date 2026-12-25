module

public import GIReduce.Table.Fixed.Chain

@[expose] public section

/-!
# Local service for a nonabelian chief step

Only one already aligned pair is passed to this operation. Its children
are rows modulo the lower subgroup. Those rows form upper-subgroup
orbits at the next level. A price is needed only for small row sets and
a logarithmic number of simple factors. All answers are compressed in H.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep GI.Bound

structure Merge (r : Rates) (d : ℕ) where
  call {G H : Type} [Group G] [Group H] {s n : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G)
    {B U : Subgroup H} [B.Normal] [U.Normal] (A : Factor s B U)
    (hn : ¬ IsMulCommutative (sectionGroup B U))
    (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker)
    (a : Fin (A.orbits ρ).count) (u : H) (c : Cells H n) : Cmd R r t (Answer H)

namespace Merge

variable {d : ℕ} {r : Rates} (M : Merge r d)

def Correct :=
  ∀ {G H : Type} [Group G] [Group H] {s n : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G)
    {B U : Subgroup H} [B.Normal] [U.Normal] (A : Factor s B U)
    (hn : ¬ IsMulCommutative (sectionGroup B U))
    (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker)
    (a : Fin (A.orbits ρ).count) (u : H) (c : Cells H n) (f : Replies R r t),
    Compatible ρ (entries c) → Valid f (M.call S t A hn ρ hb a u c) →
      Exact ((M.call S t A hn ρ hb a u c).run f)
        ((A.orbits ρ).layer.table (entries c) a ((A.orbits ρ).action.act a u))

def Priced :=
  ∀ {G H : Type} [Group G] [Group H] {s n : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G)
    {B U : Subgroup H} [B.Normal] [U.Normal] (A : Factor s B U)
    (hn : ¬ IsMulCommutative (sectionGroup B U))
    (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker)
    (a : Fin (A.orbits ρ).count) (u : H) (c : Cells H n) (f : Replies R r t),
    n ≤ t.measure R ^ 4 → Factor.ShortPower B U (t.measure R) → SmallCells s c →
      Query.Within (fun q => q.val.measure R) f (M.call S t A hn ρ hb a u c)
        (r.limits (Scales.mk d) (t.measure R))

end Merge

end GI.Tables.Fixed
