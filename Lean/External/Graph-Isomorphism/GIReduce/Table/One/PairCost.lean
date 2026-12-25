module

public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# Charging the one-block intersection

Both operands entering this procedure have already been compressed on the
base domain. The bound is uniform in the caller's original measure, even
if the supplied operands come from different calls.
-/

namespace GI.Tables.Pair

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)
    (hd : 1 ≤ d) (a b : GeneratorCoset G) (r : Rates) (t : Tables.Input G)
    (f : ∀ q : r.Request R t, q.val.Reply)

theorem size (ha : a.generators.length ≤ s ^ 2) (hb : b.generators.length ≤ s ^ 2) :
    (request hd a b).overBase.measure R ≤ t.measure R ^ 13 := by
  have hn := t.min_measure R
  have ht := t.header R
  have he : s ^ 2 ≤ t.measure R ^ 3 :=
    Size.up (by omega) (Nat.pow_le_pow_left (by omega) _) (by decide)
  apply WreathRequest.size _ _ hn
  · change s + 0 + 1 ≤ _
    omega
  · change 1 + 1 ≤ _
    omega
  · rw [WreathRequest.overBase_gens]
    exact t.gens_le R
  · simpa only [WreathRequest.overBase, request, GeneratorCoset.project, List.length_map]
      using le_trans ha he
  · simpa only [WreathRequest.overBase, request, GeneratorCoset.project, List.length_map]
      using le_trans hb he

theorem send_within (ha : a.generators.length ≤ s ^ 2) (hb : b.generators.length ≤ s ^ 2) :
    Query.Within (fun q => q.val.measure R) f (send R hd a b r t)
      (One.limits r.operation (t.measure R)) := by
  have hn := t.min_measure R
  have ht := t.header R
  have he := size R hd a b t ha hb
  have hs := Nat.pow_le_pow_left (show 1 + s ≤ t.measure R by omega) 2
  have hu : (request hd a b).overBase.measure R + (1 + s) ^ 2 + 1 ≤ t.measure R ^ 15 :=
    Size.add (by omega) (Size.plus (by omega) he hs) (Nat.one_le_pow _ _ (by omega))
  refine ⟨?_, le_rfl, ?_⟩
  · simp only [send, Query.localCost, One.limits, Nat.add_zero, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hu
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    exact he

theorem within {x y : Answer G} (hx : Compact s x) (hy : Compact s y) :
    Query.Within (fun q => q.val.measure R) f (meet R hd r t x y)
      (One.limits r.operation (t.measure R)) := by
  have hn := t.min_measure R
  have hf : Query.Within (fun q => q.val.measure R) f
      (.charge (t.measure R ^ r.operation) (.done (none : Answer G)))
      (One.limits r.operation (t.measure R)) := by
    refine ⟨?_, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [Query.localCost, Nat.add_zero, One.limits]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  cases x <;> cases y
  · exact hf
  · exact hf
  · exact hf
  · exact send_within _ _ _ _ _ _ _ (hx _ rfl) (hy _ rfl)

end GI.Tables.Pair
