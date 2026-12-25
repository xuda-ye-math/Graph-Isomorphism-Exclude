module

public import GIReduce.Table.Subset.Point

@[expose] public section

/-!
# A divide-and-conquer algorithm for a point table

Only one half of the source is selected. Try each equally sized target
subset and intersect the two answers. The merger uses all successes.
Empty and singleton domains are handled without further recursion.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (c : Cells G X)

def halves (next : Finset X → Finset X → Plan G (Result G)) (I J P Q : Finset X) :
    Plan G (Result G) :=
  (next P Q).bind fun a => (next (I \ P) (J \ Q)).bind fun b => meet a b

def split (next : Finset X → Finset X → Plan G (Result G)) (I J : Finset X) :
    Plan G (Result G) :=
  let k := I.card / 2
  let P := d.first I k
  (Query.visit (halves next I J P) (d.targets J k)).bind fun l =>
    .done (GeneratorCoset.merge l)

def bisect : ℕ → Finset X → Finset X → Plan G (Result G)
  | 0, _, _ => .done none
  | m+1, I, J =>
    if h : I.card = J.card then
      if I.card = 0 then .done (whole s)
      else if e : I.card = 1 then
        atom ρ s c (Domain.single I e) (Domain.single J (h.symm.trans e))
      else split d (bisect m) I J
    else .done none

variable (next : Finset X → Finset X → Plan G (Result G))
    (f : ∀ q : Pair G, q.Reply)

def Accurate (m : ℕ) : Prop :=
  ∀ I J : Finset X, I.card ≤ m → answers ((next I J).run f) = Exact ρ (meaning c) I J

omit [Fintype X] in
theorem pieces_exact (m : ℕ) (ih : Accurate ρ c next f m) (I J : Finset X)
    (hi : 2 ≤ I.card) (hm : I.card ≤ m+1) :
    let k := I.card / 2
    let P := d.first I k
    (⋃ a ∈ ((Query.visit (halves next I J P) (d.targets J k)).run f), answers a) =
      Exact ρ (meaning c) I J := by
  intro k P
  have hp : P ⊆ I := d.first_subset _ _
  have e : P.card = k := d.first_card I (by unfold k; omega)
  have h1 : P.card ≤ m := by unfold k at e; omega
  have h2 : (I \ P).card ≤ m := by rw [Finset.card_sdiff_of_subset hp,e]; unfold k; omega
  have he (Q : Finset X) : answers ((halves next I J P Q).run f) =
      Exact ρ (meaning c) P Q ∩ Exact ρ (meaning c) (I \ P) (J \ Q) := by
    rw [halves,Query.run_bind,Query.run_bind,meet_exact,ih _ _ h1,ih _ _ h2]
  rw [Query.visit_run]
  ext g
  constructor
  · intro h
    obtain ⟨a,ha,hg⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp ha
    rw [he] at hg
    exact exact_join _ _ _ _ hp ((d.mem_targets _).mp hQ).1 hg.1 hg.2
  · intro h
    obtain ⟨Q,hQ,hc,ha,hb⟩ := exact_split ρ _ I J hp h
    have hmem : Q ∈ d.targets J k := (d.mem_targets _).mpr ⟨hQ,hc.trans e⟩
    exact Set.mem_iUnion₂.mpr ⟨_,List.mem_map_of_mem hmem,(he Q).symm ▸
      (show g ∈ Exact ρ (meaning c) P Q ∩ Exact ρ (meaning c) (I \ P) (J \ Q) from ⟨ha,hb⟩)⟩

end GI.Tables.Subset
