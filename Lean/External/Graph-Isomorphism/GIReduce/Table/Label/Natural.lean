module

public import GIReduce.Table.Label.Sparse

@[expose] public section

/-!
# Point bisection inside a natural cluster

A cluster with q active points can use subset stabilizers with no
assumption on its local order. This file concerns construction of the
scheme. The same power set bound pays for the subset recurrence in
a terminal that does not use a short wreath request or list.
-/

namespace GI.Tables.Label.Input

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m W q : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (S : Scope R H) (p : Layer ρ σ) (h : Limits p s d W)

def points {A : Finset (Fin n)} {M K T : Subgroup H} (z : Input ρ A M K T)
    (ha : 1 ≤ A.card) (hw : 2 ^ A.card ≤ W) : Built M K d W A.card (budget A.card 0) :=
  if hs : A.card = 1 then z.point p h hs (Nat.one_le_pow _ _ (by decide))
  else
    let he : 2 ≤ A.card := by omega
    let j := Cut.half (order n) he
    let hc := z.domain.stable.capped z.actors j.sub
    let ht : T ⊓ ρ.atPoints A ≤ (Subset.action ρ).stabilizer j.part :=
      preserves_of_fixed (inf_le_right.trans (ρ.atPoints_anti j.sub))
    let y := z.stabilize S hc ht
    let hb : Preserves ρ (M ⊓ (Subset.action ρ).stabilizer j.part) j.part := inf_le_right
    let lo := points (y.low S hb) j.last ((Nat.pow_le_pow_right (by decide) j.last_lt.le).trans hw)
    let hi := points (y.high S hb) j.first ((Nat.pow_le_pow_right (by decide) j.first_lt.le).trans hw)
    let hl := (Cut.half_last (order n) he).le
    let hr : j.part.card ≤ A.card - A.card / 2 := by rw [Cut.half_first]; omega
    let child := y.partition S h.compressed j.sub
      (lo.enlarge (budget_mono hl)) (hi.enlarge (budget_mono hr))
    z.step S hc h.compressed hw child (Cut.half_pay he 0)
termination_by A.card
decreasing_by
  · exact j.last_lt
  · exact j.first_lt

variable {A : Finset (Fin n)} {M K T : Subgroup H} (hq : 2 ^ q ≤ W)
    (hp : ∀ j, (p.children j).points.length ≤ q)

def localPoints : Local p d W (3 * q) := fun {A} {_ _ _} z ha hr =>
  let hv : A.card ≤ q := by
    obtain ⟨j,hj⟩ := inside_one p ha hr
    exact (subset_cluster p hj).trans (hp j)
  let hw := (Nat.pow_le_pow_right (by decide) hv).trans hq
  (z.points S p h ha hw).enlarge
    (Nat.pow_le_pow_right (by decide) (show 3 * (A.card - 1) + 0 ≤ 3 * q by omega))

def natural (z : Input ρ A M K T) (ha : 1 ≤ A.card) :
    Built M K d W A.card (budget (A.image p.parent).card (3 * q)) :=
  z.clusters S p h (localPoints S p h hq hp) ha

end GI.Tables.Label.Input
