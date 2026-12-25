module

public import GITheory.Abelian.Preliminary.Ledger

@[expose] public section

/-!
# Passing from a containing image to a block kernel

The actual kernel need not act transitively on the simple factors.
When it misses the accepted subgroup, intersection with the accepted
subgroup lies in its center. When it contains the accepted subgroup,
the strict savings survive restriction.
-/

namespace GI.Abelian.Preliminary.Aggregate

open GI.Height Subgroup

variable {J : Type} [Group J] [Finite J] {E : Subgroup J} [E.Normal]
    (R : Subgroup J)

theorem quotient_mass :
    mass (R ⧸ E.subgroupOf R) ≤ mass (J ⧸ E) := by
  let f := (QuotientGroup.mk' E).comp R.subtype
  have hk : f.ker = E.subgroupOf R := by
    ext x
    exact QuotientGroup.eq_one_iff x.val
  have hm := mass.kernel f
  rw [hk] at hm
  have := mass.quotient (E.subgroupOf R)
  have := mass.mono f.range
  omega

omit [E.Normal] in
theorem central_mass (hc : R ≤ centralizer (E : Set J)) :
    mass (E.subgroupOf R) ≤ mass (center E) := by
  let f : E.subgroupOf R →* E :=
    (R.subtype.comp (E.subgroupOf R).subtype).codRestrict E (fun x => x.property)
  have h : ∀ x, f x ∈ center E := fun x => mem_center_iff.mpr fun y => Subtype.ext
    (mem_centralizer_iff.mp (hc x.val.property) _ y.property)
  exact mass.injective (f.codRestrict (center E) h)
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg
      (fun z : center E => z.val.val) he)))

theorem missed [R.Normal] (h : Heavy.Accept E) (miss : ¬ E ≤ R) :
    mass R ≤ mass (J ⧸ E) + mass (center E) := by
  have hq := quotient_mass (E := E) R
  have hc := central_mass R ((h.separation R inferInstance).resolve_left miss)
  rw [mass.quotient (E.subgroupOf R)]
  omega

theorem contained (h : Heavy.Accept E) (le : E ≤ R) :
    2 * mass (R ⧸ E.subgroupOf R) < mass R := by
  have := quotient_mass (E := E) R
  have := h.dominates
  have := mass.quotient (center E)
  rw [mass.quotient (E.subgroupOf R),mass.congr (subgroupOfEquivOfLe le)]
  omega

omit [Finite J] in
theorem bits {v : ℕ} (p : Admissible J v) (le : E ≤ R) :
    Nat.clog 2 (Nat.card (center (E.subgroupOf R))) ≤ v := by
  rw [Nat.card_congr (centerCongr (subgroupOfEquivOfLe le)).toEquiv]
  exact p.center E

end GI.Abelian.Preliminary.Aggregate
