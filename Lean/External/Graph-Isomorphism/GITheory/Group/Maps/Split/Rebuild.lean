module

public import GITheory.Group.Maps.Split.Search

@[expose] public section

/-!
# Split pairs survive every strong-generator repair

When a repair passes the entire right prefix, its new generator fixes
the right domain. Earlier repairs are supplied by the split search.
Thus rebuilding never inserts a letter with a nontrivial right action
and an incorrect first coordinate.
-/

namespace GI.Paired.Split

open GI.Sift

variable {G H X Y : Type*} [Group G] [Group H] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] {ρ : RightAction G X} {σ : RightAction H Y}
  {f : H →* G} {s : List (G × H)} {ys : List Y} {rest : List (X ⊕ Y)}

theorem repair_split (hs : Split f s)
    (hb : IsBase (action ρ σ) (ys.map Sum.inr ++ rest) (listGroup s))
    (hy : RightBase σ ys (listGroup s)) {r : G × H}
    (he : repair (action ρ σ) (ys.map Sum.inr ++ rest) s = some r) :
    r.1 = f r.2 ∨ r.2 = 1 := by
  induction ys generalizing s with
  | nil =>
    have h := repair_spec _ hb
    rw [he] at h
    exact Or.inr (hy r h.1 (by simp))
  | cons y ys ih =>
    rw [List.map_cons,List.cons_append] at hb he
    have hl := fixing_le (action ρ σ) (.inr y) s
    cases hh : scan (action ρ σ) (ys.map Sum.inr ++ rest)
        (fixing (action ρ σ) (.inr y) s) (stabilizerList (action ρ σ) (.inr y) s) with
    | none =>
      simp only [repair,hh] at he
      exact ih (hs.fixing_split ρ σ y) (hb.tail.mono hl) (hy.tail.mono hl) he
    | some p =>
      simp only [repair,hh,Option.some.injEq] at he
      subst r
      exact (hs.fixing_split ρ σ y).scan_split (hs.stabilizer_split ρ σ y)
        hb.tail hy.tail hl (stabilizerList_correct _ _ _).le hh

theorem rebuild_split (hs : Split f s)
    (hb : IsBase (action ρ σ) (ys.map Sum.inr ++ rest) (listGroup s))
    (hy : RightBase σ ys (listGroup s)) (n : ℕ) :
    Split f (rebuild (action ρ σ) (ys.map Sum.inr ++ rest) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [rebuild]
    cases he : repair (action ρ σ) (ys.map Sum.inr ++ rest) s with
    | none => exact hs
    | some r =>
      have hr := hs.repair_split hb hy he
      have h := repair_spec _ hb
      rw [he] at h
      have heq := listGroup_cons_eq r s h.1
      apply ih _ (by rw [heq]; exact hb) (by rw [heq]; exact hy)
      exact List.forall_mem_cons.mpr ⟨hr,hs⟩

theorem strong_split (hs : Split f s)
    (hb : IsBase (action ρ σ) (ys.map Sum.inr ++ rest) (listGroup s))
    (hy : RightBase σ ys (listGroup s)) :
    Split f (strongList (action ρ σ) (ys.map Sum.inr ++ rest) s) :=
  hs.rebuild_split hb hy _

end GI.Paired.Split
