module

public import GIReduce.Table.Label.Stabilize
public import GITheory.Table.Label.Clusters

@[expose] public section

/-!
# Recursive bisection of occupied clusters

Give the solver for one occupied cluster a budget of 2^u. A cluster
split on z occupied clusters costs at most 2^z, and both new domains
have at most ⌈z/2⌉ occupied clusters. This gives the total budget
2^(3(z − 1) + u), even when the point action has many orbits.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m W u : ℕ}
    {R : Numbered d s G} {M K T : Subgroup H} {A : Finset (Fin n)}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (S : Scope R H) (p : Layer ρ σ)

def budget (z u : ℕ) := 2 ^ (3 * (z - 1) + u)

theorem budget_mono {a b : ℕ} (h : a ≤ b) : budget a u ≤ budget b u :=
  Nat.pow_le_pow_right (by decide) (by omega)

abbrev Local (p : Layer ρ σ) (d W u : ℕ) :=
  {A : Finset (Fin n)} → {M K T : Subgroup H} → Input ρ A M K T → 1 ≤ A.card →
    (A.image p.parent).card ≤ 1 → Built M K d W A.card (2 ^ u)

abbrev LocalOn (p : Layer ρ σ) (B : Finset (Fin n)) (d W u : ℕ) :=
  {A : Finset (Fin n)} → {M K T : Subgroup H} → Input ρ A M K T → 1 ≤ A.card →
    A ⊆ B → (A.image p.parent).card ≤ 1 → Built M K d W A.card (2 ^ u)

namespace Input

variable (h : Limits p s d W) {B : Finset (Fin n)} (localPlan : LocalOn p B d W u)

def clustersOn {A : Finset (Fin n)} {M K T : Subgroup H} (z : Input ρ A M K T)
    (ha : 1 ≤ A.card) (hab : A ⊆ B) :
    Built M K d W A.card (budget (A.image p.parent).card u) :=
  if hs : (A.image p.parent).card ≤ 1 then
    (localPlan z ha hab hs).enlarge (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  else
    let E := A.image p.parent
    let he : 2 ≤ E.card := Nat.lt_of_not_ge hs
    let j := Cut.half (order m) he
    let B := j.lift p
    let hc := (z.domain.stable.image p).capped z.actors j.sub
    let y := z.stabilize S hc (stabilizes_image p j.sub)
    let hb := j.stable_lift p z.domain.stable
    let lo := clustersOn (y.low S hb) B.last (Finset.Subset.trans Finset.sdiff_subset hab)
    let hi := clustersOn (y.high S hb) B.first (Finset.Subset.trans B.sub hab)
    let l := E.card - E.card / 2
    let hl : ((A \ B.part).image p.parent).card ≤ l := by
      change ((A \ j.liftPart p).image p.parent).card ≤ _
      rw [j.image_last]
      exact (Cut.half_last _ he).le
    let hr : (B.part.image p.parent).card ≤ l := by
      change ((j.liftPart p).image p.parent).card ≤ _
      rw [j.image_first, Cut.half_first]
      unfold l E
      omega
    let child := y.partition S h.compressed B.sub
      (lo.enlarge (budget_mono hl)) (hi.enlarge (budget_mono hr))
    let hw : 2 ^ E.card ≤ W := (Nat.pow_le_pow_right (by decide)
      ((Finset.card_le_univ E).trans (Fintype.card_fin m).le)).trans h.subsets
    z.step S hc h.compressed hw child (Cut.half_pay he u)
termination_by A.card
decreasing_by
  · exact B.last_lt
  · exact B.first_lt

def clusters (solveOne : Local p d W u) (z : Input ρ A M K T) (ha : 1 ≤ A.card) :
    Built M K d W A.card (budget (A.image p.parent).card u) :=
  z.clustersOn S p h (B := A) (fun y hy _ => solveOne y hy) ha (Finset.Subset.refl _)

end Input

end GI.Tables.Label
