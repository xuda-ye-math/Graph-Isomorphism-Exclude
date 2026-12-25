module

public import GIReduce.Bound.Ordinary.Linked.Packet
public import GIReduce.Query.Bounds

@[expose] public section

/-!
# Bounded lists before the final compression

The kernel is assembled from a separately sifted list for each
successful row. Every list uses the selected top representative.
Clipping table answers keeps these estimates valid when replies
do not satisfy their specifications.
-/

namespace GI.Faithful.Linked.Input

open GI.Tables.Size

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    (M : Fin k → Fin k → Answer G)

theorem minWidth : 2 ≤ t.width := (by decide : 2 ≤ 16).trans t.large

theorem positive : 0 < t.width := (by decide : 1 ≤ 16).trans t.large

theorem fix_size (l : List G) (hl : l.length ≤ t.width^2) (p : List (Fin n))
    (hp : p.length ≤ n) : (t.fix p l).length ≤ t.width^6 := by
  obtain ⟨hm,hs,_,hn,_⟩ := t.dimensions
  have he := t.minWidth
  have ha := one (le_of_lt hm)
  have hb := one (le_of_lt hs)
  have hc := one (le_of_lt hn)
  exact (t.fix_length _ _).trans (plus he
    (plus he hl (mul (add he hb ha) (add he ha hb)))
    (mul (add he (hp.trans hc) ha) (add he ha hc)))

theorem hidden_size : t.hidden.length ≤ t.width^6 :=
  t.fix_size _ ((one t.dimensions.2.2.2.2.1).trans
    (Nat.pow_le_pow_right t.positive (by decide))) _ (t.region_length _)

def ShortRows (m : ℕ) : Prop := ∀ i j, Tables.Compact m (M i j)

theorem local_size (hs : ShortRows M m) (q : Q) (i : Fin k) :
    (t.localList M q i).length ≤ t.width^6 := by
  unfold localList
  split
  · exact Nat.zero_le _
  rename_i u h
  exact t.fix_size _ ((hs _ _ u h).trans (Nat.pow_le_pow_left (le_of_lt t.dimensions.1) _))
    _ (t.region_length _)

theorem kernel_size (hs : ShortRows M m) (q : Q) :
    (t.kernel M q).length ≤ t.width^8 := by
  rw [kernel,List.length_append]
  have hl := Query.flatMap_length_le (List.finRange k) (t.localList M q) _
    (fun i _ => t.local_size M hs q i)
  rw [List.length_finRange] at hl
  exact plus t.minWidth t.hidden_size
    (hl.trans (mul (one (le_of_lt t.dimensions.2.2.1)) (le_refl _)))

theorem before_shrink (hs : ShortRows M m) (z : Answer Q) {u : GeneratorCoset G}
    (hu : (clip s z).map (t.S.restore (t.operations M) (List.finRange k) (t.kernel M)) = some u) :
    u.generators.length ≤ t.width^9 := by
  cases z with
  | none => contradiction
  | some v =>
    simp only [clip,Option.map_some,Option.some.injEq] at hu
    subst u
    simp only [System.restore,List.length_append,List.length_map,List.length_take]
    exact plus t.minWidth ((min_le_left _ _).trans
      (Nat.pow_le_pow_left (le_of_lt t.dimensions.2.1) _)) (t.kernel_size M hs _)

def clipped (m : ℕ) (i j : Fin k) := clip m (M i j)

omit [Group G] in
theorem clipped_short : ShortRows (clipped M m) m := by
  intro i j u hu
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hu
  simp only [List.length_take]
  exact min_le_left _ _

omit [Group G] in
theorem clipped_eq (hs : ShortRows M m) : clipped M m = M :=
  funext fun i => funext fun j => clip_eq _ (hs i j)

end GI.Faithful.Linked.Input
