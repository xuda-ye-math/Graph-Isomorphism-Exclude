module

public import GITheory.Position.Algebra.Lifting
public import GITheory.Position.Algebra.Section

@[expose] public section

/-!
# Algebraic separation for lifts modulo coefficient units

Additive sums of right coefficient cosets are sufficient. The input is
a section, so the covering group is built here and does not occur in
the theorem statement.
-/

namespace GI.Position.UnitSection

universe u v

variable {R : Type*} {S : Type u} [Group S] [Ring R] (D : UnitSection S R)

def terms (L : Subgroup S) : Set R :=
  {x | ∃ g ∈ L, ∃ b : D.B, x = (D.s g : R) * ↑b}

def span (L : Subgroup S) := AddSubgroup.closure (D.terms L)

theorem term {L : Subgroup S} {g : S} (hg : g ∈ L) (b : D.B) :
    (D.s g : R) * (b : R) ∈ D.span L :=
  AddSubgroup.subset_closure ⟨g,hg,b,rfl⟩

theorem mul_coeff {L : Subgroup S} {x : R} (hx : x ∈ D.span L) (b : D.B) :
    x * (b : R) ∈ D.span L := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨g,hg,c,rfl⟩ := hx
    rw [mul_assoc]
    exact D.term hg (c*b)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact (D.span L).add_mem hx hy
  | neg x _ hx => rw [neg_mul]; exact (D.span L).neg_mem hx

theorem mul {L : Subgroup S} {x y : R} (hx : x ∈ D.span L) (hy : y ∈ D.span L) :
    x*y ∈ D.span L := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨g,hg,b,rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem _ hy =>
      obtain ⟨h,hh,c,rfl⟩ := hy
      obtain ⟨a,ha⟩ := D.product g h b c
      rw [ha]
      exact D.term (L.mul_mem hg hh) _
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact (D.span L).add_mem hu hv
    | neg u _ hu => rw [mul_neg]; exact (D.span L).neg_mem hu
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact (D.span L).add_mem hu hv
  | neg u _ hu => rw [neg_mul]; exact (D.span L).neg_mem hu

theorem coeff_mem (L : Subgroup S) (b : D.B) : (b : R) ∈ D.span L := by
  simpa only [D.unital, Units.val_one, one_mul] using D.term L.one_mem b

def ring (L : Subgroup S) : Subring R where
  toAddSubgroup := D.span L
  one_mem' := D.coeff_mem L 1
  mul_mem' := fun hx hy => D.mul hx hy

variable [Finite S] [Finite R]

theorem span_eq (L : Subgroup S) : D.span L = D.cover.span L := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨g,hg,b,rfl⟩
    exact D.cover.term (g := D.rep g) hg b
  · apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨z,hz,b,rfl⟩
    obtain ⟨a,ha⟩ := z.property
    change (z.val.2 : R) * (b : R) ∈ D.span L
    rw [ha]
    exact D.mul_coeff (D.term (g := z.val.1) hz a) b

open WreathAction

theorem separate {A X : Type v} [Group A] [Fintype X] [DecidableEq X]
    (base : DoubleTest.{u,v}) (f : S →* Wreath A X) (hf : Function.Injective f)
    (K : Subgroup S) [Group.IsPerfect K] (I : Finset X) (hk : (slots f).support K ⊆ I)
    (test : ∀ J : Finset X, Disjoint I J → J.card ≤ 1 + Nat.log 2 (Nat.card X) →
      ∀ k ∈ K, (D.s k : R) ∈ D.span ((slots f).lock (I ∪ J))) :
    ∀ k ∈ K, ∃ u : D.Bˣ, (D.s k : R) = ((u : D.B) : R) := by
  have hp : D.cover.Passes f I K := by
    intro J h hj z hz
    obtain ⟨a,ha⟩ := z.property
    change (z.val.2 : R) ∈ _
    rw [← D.span_eq, ha]
    exact D.mul_coeff (test J h hj z.val.1 hz) a
  have hc := D.cover.separate base f hf I hk hp
  intro k h
  have hv : (D.s k : R) ∈ D.B := hc (D.rep k) h
  have hw : (↑(D.s k)⁻¹ : R) ∈ D.B :=
    hc (D.rep k)⁻¹ (by rw [map_inv]; exact K.inv_mem h)
  exact ⟨⟨⟨_,hv⟩,⟨_,hw⟩,Subtype.ext (D.s k).mul_inv,Subtype.ext (D.s k).inv_mul⟩,rfl⟩

end GI.Position.UnitSection
