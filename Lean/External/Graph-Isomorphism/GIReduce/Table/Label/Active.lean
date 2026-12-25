module

public import GIReduce.Table.Label.OrbitPrice
public import GIReduce.Table.Label.Mixed

@[expose] public section

/-!
# Splitting active letters in a short cluster

The whole natural cluster can be much larger than the active subset.
The local bisections operate only on active letters. A terminal can
still use the full cluster because its degree is at most d. In
particular the power of two in the splitting bound uses the number
of active letters per cluster.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m W u : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A : Finset (Fin n)} {M K T : Subgroup H} {p : Layer ρ σ}

def Thin (p : Layer ρ σ) (A : Finset (Fin n)) (u : ℕ) :=
  ∀ j, (A.filter (fun x => p.parent x = j)).card ≤ u

inductive Active (p : Layer ρ σ) (A : Finset (Fin n)) (d u : ℕ) : Type where
  | standard (mode : Policy p u)
  | letters (short : ∀ j, (p.children j).points.length ≤ d) (thin : Thin p A u)
  | mixed (mode : Mixed p A d u)

namespace Active

variable (S : Scope R H) (p : Layer ρ σ) (h : Limits p s d W)
    (hu : 2 ^ u ≤ W) (ht : Thin p A u)

def localLetters : LocalOn p A d W (3 * u) := fun {C} {_ _ _} z hc hs hr =>
  let hv : C.card ≤ u := by
    obtain ⟨j,hj⟩ := inside_one p hc hr
    exact (Finset.card_le_card (show C ⊆ A.filter (fun x => p.parent x = j) from
      fun x hx => Finset.mem_filter.mpr ⟨hs hx,hj x hx⟩)).trans (ht j)
  let hw := (Nat.pow_le_pow_right (by decide) hv).trans hu
  (z.points S p h hc hw).enlarge
    (Nat.pow_le_pow_right (by decide) (show 3 * (C.card - 1) + 0 ≤ 3 * u by omega))

variable {p} (mode : Active p A d u)
    (hs : s ^ 2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W)

def build (z : Input ρ A M K T) (ha : 1 ≤ A.card) :
    Built M K d W A.card (allowance m u) :=
  match mode with
  | .standard b => b.build hs hn hw S z ha
  | .mixed mode => mode.build S hs hn hw z ha
  | .letters short thin =>
    let h : Limits p s d W := ⟨hs,hn,allowance_clusters.trans hw,fun j hj =>
      False.elim ((Nat.not_lt_of_le (short j)) hj)⟩
    let l : LocalOn p A d W (3 * u) := localLetters S p h (allowance_local.trans hw) thin
    let hv : (A.image p.parent).card ≤ m := (Finset.card_le_univ _).trans (Fintype.card_fin m).le
    (z.clustersOn S p h l ha (Finset.Subset.refl _)).enlarge
      (Nat.pow_le_pow_right (by decide)
        (show 3 * ((A.image p.parent).card - 1) + 3 * u ≤ 3 * m + 3 * u by omega))

end Active

end GI.Tables.Label
