module

public import GITheory.Position.Build.Order

@[expose] public section

/-!
# One level of the position forest

A single slot uses its whole local group. At a larger transitive piece
we split by a maximal proper invariant partition. The numerical and
group-theoretic conditions are proved for this same split.
-/

noncomputable section
namespace GI.Position.LocalAction
universe u v

variable {S : Type u} {X : Type v} [Group S] {D : Slots S X} {R : LocalAction.{u,v,v} D}

structure Node (P : R.Piece) (t : ℕ) where
  obs : Observation.{u,v} S
  kids : Finset R.Piece
  w : ℕ
  domain : obs.C = R.stab P.val
  strict : ∀ Q ∈ kids, Q.val ⊂ P.val
  silent : ∀ Q ∈ kids, obs.silent ≤ R.stab Q.val
  siblings : ∀ Q ∈ kids, ∀ W ∈ kids, Q ≠ W → Disjoint Q.val W.val
  split : ∀ x ∈ P.val, obs.silent ≤ D.idle x ∨ ∃ Q ∈ kids, x ∈ Q.val
  allows : P.val.card ≤ w ∨ ∃ N : Special R obs P.val, 5*N.d ≤ w
  prices : (P.val.card = 1 ∧ obs.size ⊤ ≤ 2^t ∧ w ≤ 1) ∨
    ∃ e, 2 ≤ kids.card ∧ 0 < e ∧ P.val.card = kids.card*e ∧
      (∀ Q ∈ kids, Q.val.card = e) ∧ obs.size ⊤ ≤ kids.card.factorial ∧
      Price.Cases t kids.card e (obs.size ⊤) w

namespace Node
variable {P : R.Piece} {t : ℕ}

def single (h : P.val.card = 1) (x : X) (hx : x ∈ P.val)
    (hl : Nat.card (R.atSlot x).Q ≤ 2^t) : Node P t where
  obs := R.atSlot x
  kids := ∅
  w := 1
  domain := (R.stab_one h hx).symm
  strict := by simp
  silent := by simp
  siblings := by simp
  split y hy := by
    have he : y = x := Finset.card_le_one.mp h.le y hy x hx
    subst y
    exact Or.inl (R.trivial x).le
  allows := Or.inl h.le
  prices := Or.inl ⟨h,(Subgroup.card_le_card_group _).trans hl,le_rfl⟩

def branch (A : Partition P) (w : ℕ)
    (hw : P.val.card ≤ w ∨ ∃ N : Special R A.obs P.val, 5*N.d ≤ w)
    (hc : Price.Cases t (Nat.card A.Y) A.d (A.obs.size ⊤) w) : Node P t where
  obs := A.obs
  kids := A.family
  w := w
  domain := rfl
  strict Q hQ := by
    obtain ⟨y,rfl⟩ := A.in_family.mp hQ
    exact A.block_lt y
  silent Q hQ := by
    obtain ⟨y,rfl⟩ := A.in_family.mp hQ
    exact A.silent y
  siblings Q hQ W hW hn := by
    obtain ⟨y,rfl⟩ := A.in_family.mp hQ
    obtain ⟨z,rfl⟩ := A.in_family.mp hW
    exact A.disjoint (fun he => hn (congrArg A.piece he))
  split x hx := by
    obtain ⟨y,hy⟩ := A.covers x hx
    exact Or.inr ⟨A.piece y,A.in_family.mpr ⟨y,rfl⟩,hy⟩
  allows := hw
  prices := by
    right
    rw [A.card_family]
    exact ⟨A.d,A.two,A.d_pos,A.card,fun _ h => A.size_family h,A.factorial,hc⟩

theorem exists_at [Finite S] [Fintype X] (hprim : PrimitiveOrder.{u,v} (Fintype.card X))
    (t : ℕ) (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t) (P : R.Piece) :
    Nonempty (Node P t) := by
  by_cases h : P.val.card = 1
  · obtain ⟨x,hx⟩ := P.property.nonempty
    exact ⟨single h x hx (hl x)⟩
  · obtain ⟨A⟩ := exists_partition P h
    obtain ⟨w,hw,hc⟩ := A.choose_weight hprim t hl
    exact ⟨branch A w hw hc⟩

end Node
end GI.Position.LocalAction
