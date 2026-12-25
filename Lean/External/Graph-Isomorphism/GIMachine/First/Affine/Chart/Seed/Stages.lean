module

public import GIMachine.First.Affine.Chart.Seed.Prune

@[expose] public section

/-!
# Capped traversal by equality of reached images

A nonempty list records the exact breadth-first traversal. The empty
list records overflow. Since the reached sets grow monotonically, no
later stage can return below the cap after an overflow.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open Formula Image Atom
open GI.Faithful (Perm)

def trim {G : Type} (c : ℕ) (l : List G) := if c < l.length then [] else l

section Limit

variable {G X : Type} [Group G] [DecidableEq X]
    (ρ : RightAction G X) (x : X) (s : List G) (c k : ℕ)

def limited := trim c (Sift.stages ρ x s k)

theorem limited_length : (limited ρ x s c k).length ≤ c := by
  rw [limited, trim]
  split
  · exact Nat.zero_le _
  · exact Nat.le_of_not_gt ‹_›

theorem limited_eq (h : (Sift.stages ρ x s k).length ≤ c) :
    limited ρ x s c k = Sift.stages ρ x s k :=
  ite_eq_right (not_lt_of_ge h)

theorem limited_ne : (limited ρ x s c k).length ≠ 0 ↔ (Sift.stages ρ x s k).length ≤ c := by
  rw [limited, trim]
  split
  · next h => simp [h.not_ge]
  · next h =>
    have hp := List.length_pos_of_mem (Sift.stages_one ρ x s k)
    exact iff_of_true hp.ne' (Nat.le_of_not_gt h)

theorem limited_next :
    limited ρ x s c (k+1) =
      trim c (Sift.prune ρ x (Sift.expand s (limited ρ x s c k))) := by
  by_cases h : (Sift.stages ρ x s k).length ≤ c
  · rw [limited_eq _ _ _ _ _ h, limited, Sift.stages]
  have hh : c < (Sift.stages ρ x s (k+1)).length := by
    rw [← Sift.reached_card]
    apply lt_of_lt_of_le _ (Finset.card_le_card (Sift.reached_mono ρ x s k))
    rw [Sift.reached_card]
    exact lt_of_not_ge h
  have e : limited ρ x s c k = [] := ite_eq_left (lt_of_not_ge h)
  rw [e, limited, trim, ite_eq_left hh]
  simp [Sift.expand, Sift.prune, trim]

end Limit

variable {α : Type} {Γ : Context α} {n cap k : α → ℕ}
    {G X : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (X i)]
    (ρ : ∀ i, RightAction (G i) (X i)) (x : ∀ i, X i)
    (f : ∀ i, G i →* Perm (n i)) (s : ∀ i, List (G i))

theorem trim_word (hc : Num Γ cap) (hs : PermList Γ (fun i => (s i).map (f i))) :
    PermList Γ (fun i => (trim (cap i) (s i)).map (f i)) := by
  apply Word.congr (Word.iteLt hc hs.count (PermList.empty n) hs)
  intro i
  simp only [List.length_map, trim]
  split <;> rfl

theorem limited_word (hn : Num Γ n) (hc : Num Γ cap) (hk : Num Γ k)
    (hs : PermList Γ (fun i => (s i).map (f i))) (hm : Matches Γ ρ x f) :
    PermList Γ (fun i => (limited (ρ i) (x i) (s i) (cap i) (k i)).map (f i)) := by
  let l := fun i j => limited (ρ i) (x i) (s i) (cap i) j
  let v := fun i j => (Codec.permutation (n i)).list.put ((l i j).map (f i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  refine Word.iterate (v := v) ?_ hk ?_ (Probe.space_num hn hc) ?_
  · apply trim_word f (fun _ => [1]) hc
    apply Word.congr ((PermList.empty _).cons (Scan.Table.identity hn))
    intro i
    simp only [List.map_cons, List.map_nil, map_one]
  · let t := fun z : α × ℕ => l z.1 z.2
    let e := fun z : α × ℕ => f z.1
    have old : PermList Δ (fun z => (t z).map (e z)) := Word.input Δ none
    have hd : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
    have hb : Num Δ (fun z => cap z.1) := hc.pull Prod.fst some (fun _ _ => rfl)
    have gen : PermList Δ (fun z => (s z.1).map (e z)) := Word.pull hs Prod.fst some
      (fun _ _ => rfl)
    let u := fun z : α × ℕ => Sift.expand (s z.1) (t z)
    have full : PermList Δ (fun z => (u z).map (e z)) := by
      apply Word.congr (Probe.expand hd gen old)
      intro z
      dsimp only [u]
      rw [Sift.expand_map]
    have cmp : Matches Δ (fun z => ρ z.1) (fun z => x z.1) e := by
      intro β Θ a r hr g h hg hh
      exact hm Θ (fun b => (a b).1) (fun i => r (some i)) (fun i b => hr (some i) b)
        g h hg hh
    have next := prune (fun z => ρ z.1) (fun z => x z.1) e u hd full cmp
    apply Word.congr (trim_word e (fun z => Sift.prune (ρ z.1) (x z.1) (u z)) hb next)
    intro z
    simp only [v, l, limited_next, t, e, u]
  · intro i j _
    apply Probe.list_size
    rw [List.length_map]
    exact limited_length _ _ _ _ _

theorem stages (hn : Num Γ n) (hc : Num Γ cap)
    (hs : PermList Γ (fun i => (s i).map (f i)))
    (hbound : ∀ i, (Sift.stages (ρ i) (x i) (s i) (cap i)).length ≤ cap i)
    (hk : Matches Γ ρ x f) :
    PermList Γ (fun i => (Sift.stages (ρ i) (x i) (s i) (cap i)).map (f i)) := by
  apply Word.congr (limited_word ρ x f s hn hc hc hs hk)
  intro i
  simp only [limited_eq _ _ _ _ _ (hbound i)]

end GI.RAM.First.Affine.Chart.Seed
