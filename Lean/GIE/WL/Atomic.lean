module

public import GIE.WL.First
public import GIE.Selection.Interior

@[expose] public section

/-! # Restricting the initial colors to genuine triples -/

noncomputable section
namespace GIE.WL

open GI GI.RAM.First.Image GIE.Pieces GIE.Triples GIE.Boundary Equiv
open GIE.Selection (bare W)
open GIE.Saturation (rank_lt)
open scoped Classical

variable {n : ℕ} {A : Piece n}

abbrev RealSite (A : Piece n) := Triple (Subtype A.interior)

def liftSite (x : RealSite A) : Site n := (x.1.val,x.2.1.val,x.2.2.val)

theorem flag (x : RealSite A) : initial (bare A) (liftSite x) 0 = 0 := by
  have h : (bare A).rest x.1 ∧ (bare A).rest x.2.1 ∧ (bare A).rest x.2.2 :=
    ⟨x.1.property,x.2.1.property,x.2.2.property⟩
  simp [initial,liftSite,h,bit]

theorem six (x : RealSite A) (i : Fin 6) :
    initial (bare A) (liftSite x) (i.val+1) = ofLex (atom (W A) x) i := by
  have u : (bare A).rest x.1 := x.1.property
  have v : (bare A).rest x.2.1 := x.2.1.property
  have w : (bare A).rest x.2.2 := x.2.2.property
  simp only [initial,liftSite,atom,ofLex_toLex,Cut.edge,u,v,w,Subtype.val_inj,true_and,
    Nat.add_one_ne_zero,ite_false,Nat.succ.injEq]
  rfl

private theorem tail (x : RealSite A) (i : ℕ) (e : 6 ≤ i) :
    initial (bare A) (liftSite x) i = initial (bare A) (liftSite x) 6 := by
  simp [initial,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
    show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega]

theorem atomic (x y : RealSite A) :
    start (bare A) (liftSite x) < start (bare A) (liftSite y) ↔
      sequence (W A) 0 x < sequence (W A) 0 y := by
  rw [Triples.start,refineAt,rank_lt,sequence,Closure.rounds,dense_lt]
  change (∃ i : Fin (span n), (∀ j : Fin (span n), j < i →
    initial (bare A) (liftSite x) j.val = initial (bare A) (liftSite y) j.val) ∧
    initial (bare A) (liftSite x) i.val < initial (bare A) (liftSite y) i.val) ↔ _
  have bound : 6 < span n := by unfold span; omega
  constructor
  · rintro ⟨⟨i,hi⟩,p,l⟩
    change initial (bare A) (liftSite x) i < initial (bare A) (liftSite y) i at l
    cases i with
    | zero => rw [flag,flag] at l; exact (lt_irrefl _ l).elim
    | succ i =>
      have e : i < 6 := by
        by_contra! u
        rw [tail x _ (by omega),tail y _ (by omega)] at l
        exact l.ne (p ⟨6,bound⟩ (show 6 < i+1 by omega))
      refine ⟨⟨i,e⟩,fun j v => ?_,?_⟩
      · change ofLex (atom (W A) x) j = ofLex (atom (W A) y) j
        rw [← six,← six]
        exact p ⟨_,(Nat.succ_lt_succ v).trans hi⟩ (Nat.succ_lt_succ v)
      · rwa [six x ⟨i,e⟩,six y ⟨i,e⟩] at l
  · rintro ⟨i,p,l⟩
    refine ⟨⟨i.val+1,by omega⟩,?_,?_⟩
    · rintro ⟨j,hj⟩ e
      have r : j < i.val+1 := e
      cases j with
      | zero => exact (flag x).trans (flag y).symm
      | succ j =>
        let a : Fin 6 := ⟨j,by omega⟩
        exact (six x a).trans ((p a (Nat.lt_of_succ_lt_succ r)).trans (six y a).symm)
    · exact (six x i).trans_lt (l.trans_eq (six y i).symm)

end GIE.WL
