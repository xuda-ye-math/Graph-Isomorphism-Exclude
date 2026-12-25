module

public import GITheory.Position.Build.Node

@[expose] public section

/-!
# Refinement of the orbit forests

At one level, intersecting pieces coincide. A later piece lies inside
a unique earlier piece at each earlier level. This supplies both
laminarity and the single-parent condition for the numerical argument.
-/

noncomputable section
namespace GI.Position.LocalAction

universe u v
variable {S : Type u} {X : Type v} [Group S] [Fintype X] {D : Slots S X}
  {R : LocalAction.{u,v,v} D} {t : ℕ}

structure Plan (R : LocalAction.{u,v,v} D) (t : ℕ) where
  choose : ∀ P : R.Piece, Node P t

namespace Plan

variable (H : Plan R t) {P Q V W : R.Piece} {m n : ℕ}

def atLevel : ℕ → R.Piece → Prop
  | 0, P => ∃ x, R.root x = P
  | n+1, P => ∃ Q, atLevel n Q ∧ P ∈ (H.choose Q).kids

def active (P : R.Piece) := ∃ n, H.atLevel n P

theorem first (x : X) : H.active (R.root x) := ⟨0,x,rfl⟩

theorem next (h : H.active P) (he : Q ∈ (H.choose P).kids) : H.active Q := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,P,hn,he⟩

theorem same (hp : H.atLevel n P) (hq : H.atLevel n Q) (x : X)
    (hx : x ∈ P.val) (hy : x ∈ Q.val) : P = Q := by
  induction n generalizing P Q with
  | zero =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact Subtype.ext (R.orbit_eq hx hy)
  | succ n ih =>
    obtain ⟨V,hv,hp⟩ := hp
    obtain ⟨W,hw,hq⟩ := hq
    have he := ih hv hw ((H.choose V).strict P hp |>.1 hx)
      ((H.choose W).strict Q hq |>.1 hy)
    subst W
    exact by_contra fun hn => Finset.disjoint_left.mp ((H.choose V).siblings P hp Q hq hn) hx hy

theorem ancestor (hle : m ≤ n) (hq : H.atLevel n Q) :
    ∃ P, H.atLevel m P ∧ Q.val ⊆ P.val := by
  induction n, hle using Nat.le_induction generalizing Q with
  | base => exact ⟨Q,hq,Finset.Subset.refl _⟩
  | succ k h ih =>
    obtain ⟨W,hw,hq⟩ := hq
    obtain ⟨P,hp,he⟩ := ih hw
    exact ⟨P,hp,Finset.Subset.trans ((H.choose W).strict _ hq).1 he⟩

theorem below (hle : m ≤ n) (hp : H.atLevel m P) (hq : H.atLevel n Q)
    (x : X) (hx : x ∈ P.val) (hy : x ∈ Q.val) : Q.val ⊆ P.val := by
  obtain ⟨W,hw,he⟩ := H.ancestor hle hq
  rw [H.same hp hw x hx (he hy)]
  exact he

theorem nested (hp : H.active P) (hq : H.active Q) (hn : P ≠ Q)
    (h : ¬ Disjoint P.val Q.val) : P.val ⊂ Q.val ∨ Q.val ⊂ P.val := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn'⟩ := hq
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
  rcases le_total n m with he | he
  · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr
      ⟨H.below he hn' hm x hy hx, fun e => hn (Subtype.ext e)⟩)
  · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr
      ⟨H.below he hm hn' x hx hy, fun e => hn (Subtype.ext e.symm)⟩)

theorem common_child (hle : m ≤ n) (hp : H.atLevel m P) (hq : H.atLevel n Q)
    (hv : V ∈ (H.choose P).kids) (hw : V ∈ (H.choose Q).kids) : P = Q := by
  obtain ⟨x,hx⟩ := V.property.nonempty
  have hy := ((H.choose Q).strict V hw).1 hx
  rcases hle.eq_or_lt with he | hlt
  · subst n
    exact H.same hp hq x (((H.choose P).strict V hv).1 hx) hy
  · have hv' : H.atLevel (m+1) V := ⟨P,hp,hv⟩
    have hsub := H.below hlt hv' hq x hx hy
    exact False.elim (((H.choose Q).strict V hw).2 hsub)

theorem unique (hp : H.active P) (hq : H.active Q) (hv : V ∈ (H.choose P).kids)
    (hw : V ∈ (H.choose Q).kids) : P = Q := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  rcases le_total m n with h | h
  · exact H.common_child h hm hn hv hw
  · exact (H.common_child h hn hm hw hv).symm

end Plan
end GI.Position.LocalAction
