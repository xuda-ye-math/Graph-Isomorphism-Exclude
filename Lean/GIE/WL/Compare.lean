module

public import GIE.WL.Atomic
public import GIE.WL.Order

@[expose] public section

/-! # Correspondence of all interior colors from the first round through stability -/

noncomputable section
namespace GIE.WL

open GIE.Pieces GIE.Boundary GIE.Triples Equiv
open GIE.Selection (bare W)
open scoped Classical

variable {n : ℕ} {A : Piece n} {c : Dye n} {d : Name (Subtype A.interior)}

def Agrees (A : Piece n) (c : Dye n) (d : Name (Subtype A.interior)) :=
  ∀ x y : RealSite A, c (liftSite x) < c (liftSite y) ↔ d x < d y

theorem Agrees.eq (h : Agrees A c d) (x y : RealSite A) :
    c (liftSite x) = c (liftSite y) ↔ d x = d y :=
  tied (h x y) (h y x)

theorem Agrees.advance (h : Agrees A c d) (e : ∀ w, c w < width n) :
    Agrees A (step (bare A) c) (update d) := by
  intro x y
  rw [step_order _ e,update_order,h x y,h.eq x y]
  apply or_congr_right
  apply and_congr_right
  intro _
  apply change_rows (f := fun w : RealSite A => fun z : Subtype A.interior =>
    encoded (bare A) c (liftSite w) z) (g := joint d)
  intro i j u v
  simp only [encoded]
  rw [pack_lt (e _) (e _) (e _) (e _)]
  simp only [joint,Prod.Lex.lt_iff,ofLex_toLex]
  exact or_congr (h (u,i.2.1,i.2.2) (v,j.2.1,j.2.2))
    (and_congr (h.eq (u,i.2.1,i.2.2) (v,j.2.1,j.2.2))
      (or_congr (h (i.1,u,i.2.2) (j.1,v,j.2.2))
        (and_congr (h.eq (i.1,u,i.2.2) (j.1,v,j.2.2))
          (h (i.1,i.2.1,u) (j.1,j.2.1,v)))))

theorem rounds_match (A : Piece n) (i : ℕ) :
    Agrees A (series (bare A) i) (sequence (W A) i) := by
  induction i with
  | zero => exact fun x y => atomic x y
  | succ i ih => exact ih.advance (series_bound _ _)

theorem final_match (A : Piece n) :
    Agrees A (stable (bare A)) (finalName (W A)) := by
  have s : Stops (W A) (depth n) := by
    intro x y e
    apply (rounds_match A _).eq x y |>.mp
    change step (bare A) (stable (bare A)) (liftSite x) =
      step (bare A) (stable (bare A)) (liftSite y)
    rw [fixed]
    exact ((rounds_match A _).eq x y).mpr e
  rw [← after _ (least _ s)]
  exact rounds_match _ _

theorem pair_order (A : Piece n) (x y z w : Subtype A.interior) :
    pairColor (bare A) x y < pairColor (bare A) z w ↔
      pair (W A) x y < pair (W A) z w :=
  final_match A (x,y,y) (z,w,w)

theorem pair_equal (A : Piece n) (x y z w : Subtype A.interior) :
    pairColor (bare A) x y = pairColor (bare A) z w ↔
      pair (W A) x y = pair (W A) z w :=
  (final_match A).eq (x,y,y) (z,w,w)

end GIE.WL
