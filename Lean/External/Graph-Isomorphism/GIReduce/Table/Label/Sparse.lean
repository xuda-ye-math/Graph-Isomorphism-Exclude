module

public import GIReduce.Table.Label.ClusterSplit
public import GITheory.Table.Label.Tuple

@[expose] public section

/-!
# Building a scheme from small local groups

Inside one cluster, stabilize the tuple of all active points. Its index
is at most the local image order. All remaining splits are ordinary
groupings with no further row expansion. The construction itself needs
only the action, generators, and a cap on each local order.
-/

namespace GI.Tables.Label.Input

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m W u : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (S : Scope R H) (p : Layer ρ σ) (h : Limits p s d W)

def fixed {A : Finset (Fin n)} {M K T : Subgroup H} (z : Input ρ A M K T)
    (ha : 1 ≤ A.card) (hm : M ≤ ρ.atPoints A) : Built M K d W A.card 1 :=
  if hs : A.card = 1 then z.point p h hs le_rfl
  else
    let j := Cut.half (order n) (show 2 ≤ A.card by omega)
    let hn := hm.trans (ρ.atPoints_anti j.sub)
    let hb := preserves_of_fixed hn
    let hl := hm.trans (ρ.atPoints_anti (Finset.sdiff_subset (t := j.part)))
    let hr : middle ρ j.part M T ≤ ρ.atPoints j.part := sup_le inf_le_right hn
    let lo := fixed (z.low S hb) j.last hl
    let hi := fixed (z.high S hb) j.first hr
    z.partition S h.compressed j.sub lo hi
termination_by A.card
decreasing_by
  · exact j.last_lt
  · exact j.first_lt

variable {A : Finset (Fin n)} {M K T : Subgroup H}
    (hu : 2 ^ u ≤ W) (ho : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u)

def localListed : Local p d W u := fun {A} {M K T} z ha hr =>
  if hs : A.card = 1 then z.point p h hs (Nat.one_le_pow _ _ (by decide))
  else
    let hc : Capped z.actors (tuple ρ A) Subtype.val (2 ^ u) := by
      obtain ⟨j,hj⟩ := inside_one p ha hr
      exact z.domain.stable.tuple_cap p z.actors ha hj (ho j)
    let ht : T ⊓ ρ.atPoints A ≤ (tuple ρ A).stabilizer Subtype.val := by
      rw [tuple_fixed]
      exact inf_le_right
    let y := z.stabilize S hc ht
    let hm : M ⊓ (tuple ρ A).stabilizer Subtype.val ≤ ρ.atPoints A := by
      rw [tuple_fixed]
      exact inf_le_right
    z.step S hc h.compressed hu (y.fixed S p h ha hm) (Nat.mul_one _).le

def sparse (z : Input ρ A M K T) (ha : 1 ≤ A.card) :
    Built M K d W A.card (budget (A.image p.parent).card u) :=
  z.clusters S p h (localListed S p h hu ho) ha

end GI.Tables.Label.Input
