module

public import GIReduce.Table.Label.Price

@[expose] public section

/-!
# Charges for a refinement

Building the fragment table has one two-operand intersection per
fragment pair. The number of alternatives never exceeds the length of
the expanded target list. Grouping this list and forming the fragment
labels uses the supplied generator names.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} {M K P Q : Subgroup H}
    (S : Scope R H) (h : Scale R r t W) (hd : 1 ≤ d) (f : Replies R r t)
    (e : Refinement M K P Q) (L : Side H I) (B : Side H J)

include h

theorem refine_setup (hp : e.lower.gens.length ≤ W) (hq : e.upper.gens.length ≤ W)
    (hl : (L.fragments e.reps).rows.length ≤ W) (hb : (B.fragments e.reps).rows.length ≤ W) :
    refineUnits e L B s * t.measure R ^ r.operation ≤ W ^ 19 := by
  have ht := Size.plus h.two (Size.add h.two (Size.one hl) (Size.one hb)) (Size.one h.one)
  have hs := Nat.pow_le_pow_left ht 4
  rw [← Nat.pow_mul] at hs
  have hu := Size.plus h.two (Size.add h.two (Size.one hp) (Size.one hq)) (Size.one h.one)
  exact Size.mul (Size.mul (Size.mul hs hu) h.gens) (Size.one h.operation)

theorem target_setup [DecidablePred (· ∈ Q)] (hb : (B.fragments e.reps).rows.length ≤ W) :
    (targets B Q e.reps).length * (s ^ 2 + 1) * t.measure R ^ r.operation ≤ W ^ 5 :=
  Size.mul (Size.mul (Size.one (((B.fragments e.reps).group_count Q).trans hb)) h.gens)
    (Size.one h.operation)

theorem Name.cell_price (p : Name P) (c : Grid H I J) (hc : Small s c) (u : I × H) (v : J × H) :
    Query.Within (fun q => q.val.measure R) f (p.cell S r t hd L B c u v)
      ⟨W ^ 18, W ^ 1, W ^ 26⟩ := by
  let l := [c u.1 v.1, p.move S (u.2 * L.label u.1) (v.2 * B.label v.1)]
  have hl : ∀ z ∈ l, Compact s z := by
    simp only [l,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨hc _ _,p.move_compact _ _ _⟩
  have hm := Size.one (show l.length + 2 ≤ W from le_trans (by change 4 ≤ 16; decide) h.lower)
  apply Charges.raise (S.impose_within r t hd l f hl)
  · exact Size.plus h.two (Size.mul (Size.mul hm h.gens) (Size.one h.operation))
      (Size.mul hm (h.fee 15))
  · exact (Nat.le_succ _).trans hm
  · exact Size.up h.two (Nat.pow_le_pow_left h.packet _) (by decide)

theorem refine_table [DecidableEq I] [DecidableEq J] [DecidableEq H]
    (hl : (L.fragments e.reps).rows.length ≤ W) (hb : (B.fragments e.reps).rows.length ≤ W)
    (c : Grid H I J) (hc : Small s c) :
    Query.Within (fun q => q.val.measure R) f
      (tabulate (L.fragments e.reps) (B.fragments e.reps) (e.lower.cell S r t hd L B c))
      ⟨W ^ 20, W ^ 3, W ^ 26⟩ := by
  have ha := Size.mul (Size.one hl) (Size.one hb)
  have he := tabulate_within (L.fragments e.reps) (B.fragments e.reps)
    (e.lower.cell S r t hd L B c) f (b := ⟨W ^ 18,W ^ 1,W ^ 26⟩)
    (fun u _ v _ => e.lower.cell_price S h hd f L B c hc u v)
  exact Charges.raise he (Size.mul ha le_rfl) (Size.mul ha le_rfl) le_rfl

end GI.Tables.Label
