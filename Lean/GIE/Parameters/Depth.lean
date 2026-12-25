module

public import GIE.Parameters.Recursive

@[expose] public section

/-! # Strict loss of interior vertices forces an empty final layer -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Boundary GIE.Pieces GIE.Closure GIE.Trees GIE.Selection Equiv
open scoped Classical

variable {n b t k : ℕ} {A : Piece n} {G : Ink n}

structure Ready (A : Piece n) (t b k d : ℕ) : Prop where
  valid : Valid t b k A
  bound : amount A.mark ≤ b
  live : ∀ x, A.inside x → ∃ y, A.interior y
  small : amount A.interior ≤ n-d

theorem blank (G : Ink n) (d : ℕ) : Ready ((Area.blank n).draw G) t b k d := by
  refine ⟨empty (fun _ h => h),?_,fun _ h => False.elim h,?_⟩ <;>
    simp [Area.blank,Area.draw,Piece.interior,amount]

theorem Ready.child {d : ℕ} (a : Ready A t b k d) {j : Fin n} (h : (core A t k).first j) :
    Ready ((core A t k).child j) t b k (d+1) := by
  refine ⟨a.valid.child h,a.valid.rim j,fun _ _ => ⟨j,?_⟩,?_⟩
  · rw [Cut.child_interior]
    exact h
  · have := (shrinks a.valid h).trans_le a.small
    omega

theorem ready (h : Works G t b k) (hk : k ≠ 0) (d : ℕ) (i : Fin n) :
    Ready (G.piece b t k d i) t b k d := by
  induction d generalizing i with
  | zero =>
    change Ready ((Layer.root n i).draw G) t b k 0
    unfold Layer.root
    split
    · refine ⟨h,?_,fun x u => ⟨x,u,id⟩,?_⟩
      · simp [Area.draw,Area.all,amount]
      · exact (Finite.card_subtype_le _).trans_eq (Nat.card_fin _)
    · exact blank _ _
  | succ d ih =>
    by_cases e : ∃ j, Layer.parent G b t k (G.tree b t k d) j i
    · obtain ⟨j,w⟩ := e
      have v : (Cores.route (G.piece b t k d j) b t k).first i := w
      rw [Ink.at_child v,Cores.route_positive hk]
      rw [Cores.route_positive hk] at v
      exact (ih j).child v
    · change Ready ((Layer.descend G b t k (G.tree b t k d) i).draw G) t b k (d+1)
      rw [Ink.last i e]
      exact blank _ _

theorem pass (h : Works G t b k) (hk : k ≠ 0) : G.Pass b t k := by
  constructor
  · intro d i
    have a := ready h hk d.val i
    refine ⟨a.bound,?_,.inr a.valid.accepts⟩
    rw [Cores.route_positive hk]
    exact a.valid.rim
  · intro i x v
    have a := ready h hk n i
    obtain ⟨y,r⟩ := a.live x v
    have w : 0 < amount (G.piece b t k n i).interior :=
      Nat.card_pos_iff.mpr ⟨⟨⟨y,r⟩⟩,inferInstance⟩
    have := a.small
    omega

end GIE.Parameters
