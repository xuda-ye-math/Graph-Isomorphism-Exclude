module

public import GITheory.Group.Blocks.Children

@[expose] public section

/-!
# Width and depth of the primitive block forest

An active block has more points than the integer square root. There
are at most that many active blocks. Every split leaves each point
in a class of at most half the previous size.
-/

namespace GI.Service.Partition

variable {G X : Type*} [Group G] [Fintype X] {D : Domain G X}
    {P Q : Partition D} {x : X}

namespace MaximalLevel

variable (h : P.MaximalLevel Q)
include h

theorem width_le (x : X) : Q.width x ≤ P.width x :=
  Fintype.card_le_of_injective (fun y : Q.Block x => ⟨y.val,h.admissible.1 y.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun z : P.Block x => z.val) e))

theorem half (ho : P.InsideOrbits) (hx : P.Large x) :
    2 * Q.width x ≤ P.width x := by
  obtain ⟨y,hy,hne⟩ := h.admissible.2 x hx
  obtain ⟨g,_,hg⟩ := ho (P.r.symm hy)
  let f (z : Q.Block x) : P.Block x := ⟨z.val,h.admissible.1 z.property⟩
  have hmove (z : Q.Block x) : Q.r (D.ρ.act z.val g) y := hg ▸ Q.invariant z.property g
  let t (z : Q.Block x) : P.Block x :=
    ⟨D.ρ.act z.val g,P.r.trans (h.admissible.1 (hmove z)) hy⟩
  have disjoint (a b : Q.Block x) (he : f a = t b) : False := by
    have hi : a.val = D.ρ.act b.val g := congrArg Subtype.val he
    exact hne (Q.r.trans (Q.r.symm (hmove b)) (hi ▸ a.property))
  have hi : Function.Injective (Sum.elim f t) := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : P.Block x => z.val) he))
    · exact (disjoint _ _ he).elim
    · exact (disjoint _ _ he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext ((D.ρ.actEquiv g).injective (congrArg Subtype.val he)))
  rw [two_mul]
  simpa only [Fintype.card_sum,width] using Fintype.card_le_of_injective _ hi

end MaximalLevel

variable (P)

/-- Used only to count the active classes. Representatives chosen
here never enter the computed partition. -/
abbrev Active := {a : Quotient P.r // P.Large a.out}

theorem active_size : Nat.card P.Active ≤ Nat.sqrt (Fintype.card X) := by
  classical
  let := Fintype.ofFinite P.Active
  let f : (Σ a : P.Active, P.Block a.val.out) → X := fun p => p.2.val
  have hi : Function.Injective f := by
    rintro ⟨a,y⟩ ⟨b,z⟩ he
    have hy : Quotient.mk P.r y.val = a.val :=
      (Quotient.sound y.property).trans a.val.out_eq
    have hz : Quotient.mk P.r z.val = b.val :=
      (Quotient.sound z.property).trans b.val.out_eq
    have hab : a = b := Subtype.ext (hy.symm.trans ((congrArg (Quotient.mk P.r) he).trans hz))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext he)
  let n := Fintype.card X
  have hcard : Nat.card P.Active * (Nat.sqrt n + 1) ≤ n := by
    calc
      _ = ∑ _ : P.Active, (Nat.sqrt n + 1) := by simp [Nat.card_eq_fintype_card]
      _ ≤ ∑ a : P.Active, Nat.card (P.Block a.val.out) := by
        apply Finset.sum_le_sum
        intro a _
        rw [Nat.card_eq_fintype_card]
        exact Nat.sqrt_lt.mpr (by rw [← pow_two]; exact a.property)
      _ ≤ n := by
        rw [← Nat.card_sigma,← show Nat.card X = n from Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective _ hi
  by_contra! hgt
  have he := (Nat.mul_le_mul_right (Nat.sqrt n + 1) (show Nat.sqrt n + 1 ≤ Nat.card P.Active from
    hgt)).trans hcard
  exact (Nat.lt_succ_self _).not_ge (Nat.le_sqrt.mpr he)

end GI.Service.Partition
