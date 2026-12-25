module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Masks
public import GIMachine.First.Quartic.Terminal.Digits

@[expose] public section

/-!
# Enumerating all requested subsets in their original order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.RAM.First.Quartic.Terminal

variable {X : Type} [DecidableEq X]

/-- Full binary enumeration followed by a cardinality test preserves
the order in which the bounded recursion visits its leaves. -/
theorem filter_choices (xs : List X) (hn : xs.Nodup) (m k : ℕ) (hm : xs.length ≤ m) :
    (Subset.choices xs m).filter (fun B => decide (B.card ≤ k)) = Subset.choices xs k := by
  induction xs generalizing m k with
  | nil => simp [Subset.choices]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    cases m with
    | zero => simp at hm
    | succ m =>
      have h : xs.length ≤ m := Nat.le_of_succ_le_succ hm
      have hc (B : Finset X) (hb : B ∈ Subset.choices xs m) :
          (insert x B).card = B.card+1 :=
        Finset.card_insert_of_notMem (fun hp => hx ((Subset.choices_iff.mp hb).1 x hp))
      rw [Subset.choices,List.filter_append,List.filter_map,ih hs (m+1) k (by omega)]
      cases k with
      | zero =>
        have e : ((Subset.choices xs m).filter
            ((fun B => decide (B.card ≤ 0)) ∘ insert x)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro _ _
          simp
        rw [e,List.map_nil,List.append_nil,Subset.choices]
        cases xs <;> rfl
      | succ k =>
        have e : ((Subset.choices xs m).filter
            ((fun B => decide (B.card ≤ k+1)) ∘ insert x)) =
            (Subset.choices xs m).filter (fun B => decide (B.card ≤ k)) := by
          apply List.filter_congr
          intro B hb
          simp [hc B hb]
        rw [e,ih hs m k h,Subset.choices]

namespace Board

variable (A : Board)

abbrev all := Subset.choices A.d.points A.d.points.length

theorem ranks : A.all.map (GI.RAM.First.Quartic.Terminal.rank A.d.points) = List.range (2^A.n) := by
  rw [all,addresses A.d.distinct le_rfl,Ordered.length]

theorem count_all : A.all.length = 2^A.n := by
  have h := congrArg List.length A.ranks
  rwa [List.length_map,List.length_range] at h

end Board
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

