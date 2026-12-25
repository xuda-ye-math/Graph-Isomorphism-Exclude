module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Pass

@[expose] public section

/-!
# Numbering the computed marks with a common width

In a row with fewer marks than the largest row the unused letters
retain their local index. Transport identifies the sizes of its two
endpoints, so the unused part is stable under composition.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

variable {G X : Type} [Group G] [Fintype X] (F : Board G X)

theorem points_nodup : F.points.Nodup :=
  (List.nodup_finRange _).sigma fun _ => List.nodup_finRange _

def rank : F.Mark ≃ Fin F.points.length where
  toFun p := ⟨F.points.idxOf p,List.idxOf_lt_length_of_mem (F.covers p)⟩
  invFun := F.points.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf F.points_nodup i)

theorem mark_card : Nat.card F.Mark = F.points.length := by
  rw [Nat.card_congr F.rank, Nat.card_fin]

variable {F} {D H : Board G X} {w : ℕ}

def letter (h : F.points.length ≤ w) (p : F.Mark) : Fin w :=
  (F.rank p).castLE h

theorem letter_injective (h : F.points.length ≤ w) : Function.Injective (letter h) :=
  fun _ _ e => F.rank.injective (Fin.ext (congrArg (@Fin.val w) e))

theorem letter_exists (h : F.points.length ≤ w) (z : Fin w) (hz : z.val < F.points.length) :
    ∃ p, letter h p = z := by
  refine ⟨F.rank.symm ⟨z.val,hz⟩,?_⟩
  rw [letter,Equiv.apply_symm_apply]
  rfl

namespace Pass

variable [DecidableEq X] [DecidableEq G] (u : Pass F D)

include u in
theorem length_eq : F.points.length = D.points.length := by
  rw [← F.mark_card, ← D.mark_card, Nat.card_congr u.equiv]

def stretch (h : D.points.length ≤ w) (z : Fin w) : Fin w :=
  if hz : z.val < F.points.length then letter h (u.shift (F.rank.symm ⟨z.val,hz⟩)) else z

theorem stretch_letter (h : F.points.length ≤ w) (k : D.points.length ≤ w) (p : F.Mark) :
    u.stretch k (letter h p) = letter k (u.shift p) := by
  rw [stretch,dite_eq_left (show (letter h p).val < F.points.length from (F.rank p).isLt)]
  change letter k (u.shift (F.rank.symm (F.rank p))) = _
  rw [Equiv.symm_apply_apply]

theorem stretch_comp (v : Pass D H) (r : Pass F H)
    (he : ∀ w, r.map w = v.map (u.map w))
    (k : D.points.length ≤ w) (l : H.points.length ≤ w) (z : Fin w) :
    r.stretch l z = v.stretch l (u.stretch k z) := by
  by_cases hz : z.val < F.points.length
  · obtain ⟨p,rfl⟩ := letter_exists (u.length_eq.le.trans k) z hz
    rw [r.stretch_letter, u.stretch_letter, v.stretch_letter, u.shift_comp v r he]
  have hn : ¬ z.val < D.points.length := by rwa [← u.length_eq]
  rw [stretch,dite_eq_right hz,stretch,stretch,dite_eq_right hz,dite_eq_right hn]

theorem stretch_inner (r : Pass F F) (g : G)
    (he : ∀ w, r.map w = MulAut.conjNormal g w) (h : F.points.length ≤ w) :
    (∀ z : Fin w, r.stretch h z = z) ↔ F.marked g = 1 := by
  constructor
  · intro hf
    refine Equiv.ext fun p => letter_injective h ?_
    change letter h (F.marked g p) = letter h p
    rw [← shift_inner r g he, ← r.stretch_letter h, hf]
  intro hf z
  by_cases hz : z.val < F.points.length
  · obtain ⟨p,rfl⟩ := letter_exists h z hz
    rw [r.stretch_letter, shift_inner r g he, hf,Equiv.Perm.one_apply]
  rw [stretch,dite_eq_right hz]

end Pass
end GI.Abelian.Heavy.Compute.Central.Board

