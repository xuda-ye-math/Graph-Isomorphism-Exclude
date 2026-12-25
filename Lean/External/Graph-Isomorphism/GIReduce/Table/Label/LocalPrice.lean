module

public import GIReduce.Table.Label.Scale

@[expose] public section

/-!
# Power set costs at either level of a terminal

The same subset recurrence acts on clusters and on the points of a
single cluster. In both cases, the largest dimension m has 2^m ≤ W.
The call count uses 3m ≤ max(16,2^m).
-/

namespace GI.Tables.Label.Frontier

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d W m : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} (S : Scope R H)
    (h : Scale R r t W) (hm : m ≤ W) (hp : 2 ^ m ≤ W)

include h hp in
theorem triple : m * 3 ≤ W := by
  by_cases he : 4 ≤ m
  · apply le_trans _ hp
    clear hp
    induction m,he using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [Nat.pow_succ]; omega
  exact le_trans (by omega) h.lower

include h hm

include hp in
theorem overhead_bound : overhead m s * t.measure R ^ r.operation ≤ W ^ 14 := by
  have ha := Nat.pow_le_pow_left (Size.add h.two (Size.one hm) (Size.one h.one)) 4
  rw [← Nat.pow_mul] at ha
  have hs := Nat.pow_le_pow_left hp 2
  exact Size.mul (Size.mul (Size.mul ha hs) h.gens) (Size.one h.operation)

theorem entry_bound : entryWork (t.measure R) r.operation m s ≤ W ^ 20 := by
  have he := Size.one h.operation
  have ha := Size.one (le_trans (by decide : 4 ≤ 16) h.lower)
  have hb := Size.plus h.two (Size.mul (Size.mul ha h.gens) he) (Size.mul ha (h.fee 15))
  exact Size.plus h.two (Size.mul (Size.mul (Size.one hm) h.gens) he) (Size.mul (Size.one hm) hb)

include hp in
theorem bound (hd : 1 ≤ d) (f : Replies R r t) (c : Cells H m) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (solve S r t hd c)
      ⟨W ^ 23, W ^ 3, W ^ 13⟩ := by
  have hm' := Size.one hm
  have hs := Size.one hp
  apply Charges.raise (solve_within S r t hd c f hc)
  · exact Size.plus h.two (overhead_bound h hm hp) (Size.mul hm' (Size.mul hs (entry_bound h hm)))
  · exact Size.mul hm' (Size.mul hs (Size.one (triple h hp)))
  · exact Nat.pow_le_pow_left h.packet _

end GI.Tables.Label.Frontier

namespace GI.Tables.Fixed.Aligned

open GI.Faithful GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} (S : Scope R H)
    (x : Aligned H) (h : Scale R r t W)

include h in
theorem subsets_bound (hm : x.m ≤ W) (hn : x.degree ≤ W) (hp : 2 ^ x.degree ≤ W)
    (hd : 1 ≤ d) (f : Replies R r t) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (x.subsets S r t hd)
      ⟨W ^ 24, W ^ 3, W ^ 13⟩ := by
  have h₁ := Size.mul (Size.add h.two (Size.one hm) (Size.one h.one)) h.raw
  have h₂ := Nat.pow_le_pow_left (Size.add h.two (Size.one hn) (Size.one h.one)) 2
  rw [← Nat.pow_mul] at h₂
  have hu := Size.mul (Size.plus h.two h₁ (Size.mul h₂ h.gens)) (Size.one h.operation)
  apply Charges.raise _ (Size.plus h.two hu (le_refl (W ^ 23))) le_rfl le_rfl
  apply Charges.charge
  rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero, Query.requests_bind,
    Query.requests, List.append_nil]
  exact Frontier.bound _ h hn hp hd f _ (x.restricted_small S hc)

end GI.Tables.Fixed.Aligned
