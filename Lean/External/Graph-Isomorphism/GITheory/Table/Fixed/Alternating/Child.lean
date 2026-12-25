module

public import GITheory.Table.Fixed.Alternating.Degree

@[expose] public section

/-!
# One recursive search step

Two normal pieces of the perfect residual form the next search
group. It acts on the original faithful domain and has a natural
alternating model on strictly fewer letters.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service

structure Candidates (G : Type) [Group G] (k n : ℕ) where
  data : List G
  hits : Hits data k
  bound : data.length ≤ listingBound k n

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
  [Nontrivial G] {k : ℕ} (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def stable (M : Subgroup G) (t : List M) (ht : listGroup t = ⊤) :
    {l : List (residual M (Fintype.card X)) // listGroup l = ⊤ ∧ l.length ≤ Fintype.card X ^ 2} := by
  let E := D.restrict M
  let u := NormalList.derived E.ρ E.points t (Fintype.card X ^ 2)
  have hu : listGroup u = residual M (Fintype.card X) :=
    NormalList.derived_correct E.ρ E.points t E.faithful E.covers ht _
  refine ⟨fullList _ u hu, fullList_eq _ _ _,?_⟩
  rw [fullList,liftList_length, pow_two,← Nat.card_eq_fintype_card]
  exact NormalList.derived_length E.ρ E.points t E.faithful E.covers _

namespace Step

abbrev M := listGroup (maximal D s hs)
abbrev R := residual (M D s hs) (Fintype.card X)

variable (h : Model G (k+1))
  (hl : limit (degree D s hs h).val < D.order (maximal D s hs))

include hl in
theorem enough {Y : Type} [Fintype Y] [DecidableEq Y] (hv : 5 ≤ Fintype.card Y)
    (e : G ≃* alternatingGroup Y) :
    Nontrivial (R D s hs) ∧ ∀ g ≠ 1, ∃ u, Block (projection (M D s hs) (Fintype.card X) e) g u := by
  rw [D.order_eq,degree_eq D s hs h hv e] at hl
  exact blocks D (maximal_spec D s hs).1 e hv hl

include hl in
theorem nontrivial : Nontrivial (R D s hs) := by
  obtain ⟨Y,_,_,hv,_,⟨e⟩⟩ := h
  exact (enough D s hs _ hl hv e).1

variable (P : Piece (R D s hs) (Fintype.card X)) (Q : Piece P.sub (Fintype.card X))

include hl in
theorem child : Model Q.sub k := by
  obtain ⟨Y,_,_,hv,hk,⟨e⟩⟩ := h
  have : Nontrivial Q.sub := Q.sub.nontrivial_iff_ne_bot.mpr Q.ne
  obtain ⟨g,hg,hne⟩ := Q.sub.exists_ne_one_of_nontrivial
  obtain ⟨u,hu⟩ := (enough D s hs _ hl hv e).2 g.val (fun he => hne (Subtype.ext he))
  obtain ⟨j,_⟩ := Block.extract (faithful _ _ _) P Q hg hu
  exact ⟨u,inferInstance,inferInstance,by rw [Fintype.card_coe]; exact hu.large,
    by rw [Fintype.card_coe]; exact Nat.le_of_lt_succ (hu.proper.trans_le hk),⟨j⟩⟩

def restore (l : Candidates Q.sub k (Fintype.card X))
    (hl : limit (degree D s hs h).val < D.order (maximal D s hs)) :
    Candidates G (k+1) (Fintype.card X) where
  data := l.data.map fun g => g.val.val.val.val
  hits := by
    intro Y _ _ hv hk e
    obtain ⟨g,hg,ht⟩ := descend _ (faithful _ _ _) (enough D s hs h hl hv e).2 P Q hk l.hits
    exact ⟨_,List.mem_map.mpr ⟨g,hg,rfl⟩,ht⟩
  bound := by
    rw [List.length_map]
    exact l.bound.trans (listingBound_mono (Nat.le_succ _))

end Step
end GI.Tables.Fixed.Recognition
