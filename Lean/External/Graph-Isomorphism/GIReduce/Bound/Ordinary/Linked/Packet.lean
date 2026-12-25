module

public import GIReduce.Bound.Ordinary.Linked.Answer
public import GIReduce.Table.StringSize

@[expose] public section

/-!
# Size of the projected rectangular table

The packet records the actual top permutations and their action on
all row indices. A cell has at most the square of the top degree
many generators after compression, even on invalid entry traces.
-/

namespace GI.Faithful.Linked.Input

open GI.Tables.Size

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    (M : Fin k → Fin k → Answer G)

def width := max 16 (max (m+1) (max (s+1) (max (k+1)
  (max (n+1) (max t.generators.length t.numbered.gens.length)))))

theorem large : 16 ≤ t.width := le_max_left _ _

theorem width_le {N : ℕ} (h : 16 ≤ N) (hm : m+1 ≤ N) (hs : s+1 ≤ N)
    (hk : k+1 ≤ N) (hn : n+1 ≤ N) (hg : t.generators.length ≤ N)
    (hq : t.numbered.gens.length ≤ N) : t.width ≤ N :=
  max_le h (max_le hm (max_le hs (max_le hk (max_le hn (max_le hg hq)))))

theorem dimensions :
    m+1 ≤ t.width ∧ s+1 ≤ t.width ∧ k+1 ≤ t.width ∧ n+1 ≤ t.width ∧
      t.generators.length ≤ t.width ∧ t.numbered.gens.length ≤ t.width := by
  have h := (max_le_iff.mp (le_refl t.width)).2
  simpa only [max_le_iff] using h

theorem packet_size (h : t.passes M = true) :
    (t.table M h).measure t.numbered ≤ t.width^14 := by
  obtain ⟨_,hs,hk,_,_,hq⟩ := t.dimensions
  apply packet _ t.large hs hk
  · simpa only [Tables.Input.packet,List.length_map] using hq
  intro i j u hu
  change (t.project M i j).map (GeneratorCoset.project t.numbered.action) = some u at hu
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hu
  change (v.generators.map t.numbered.action).length ≤ t.width^3
  rw [List.length_map]
  exact ((t.compact M i j v hv).trans (Nat.pow_le_pow_left (le_of_lt hs) _)).trans
    (Nat.pow_le_pow_right (by have := t.large; omega) (by decide))

theorem samples_length (i j : Fin k) :
    (samples (t.project M i j)).length ≤ t.width^3 := by
  cases h : t.project M i j with
  | none => exact Nat.zero_le _
  | some u =>
    rw [samples,List.length_cons,List.length_map]
    have hw := t.large
    exact plus (by omega : 2 ≤ t.width)
      ((t.compact M i j u h).trans (Nat.pow_le_pow_left (le_of_lt t.dimensions.2.1) _))
      (one (by omega : 1 ≤ t.width))

theorem trials :
    k^4 * (s^2+1)^3 ≤ t.width^13 := by
  obtain ⟨_,hs,hk,_⟩ := t.dimensions
  have hw := t.large
  have h : s^2+1 ≤ t.width^3 := plus (by omega : 2 ≤ t.width)
    (Nat.pow_le_pow_left (le_of_lt hs) _) (one (by omega : 1 ≤ t.width))
  exact mul (Nat.pow_le_pow_left (le_of_lt hk) 4)
    ((Nat.pow_le_pow_left h 3).trans_eq (pow_mul _ _ _).symm)

end GI.Faithful.Linked.Input
