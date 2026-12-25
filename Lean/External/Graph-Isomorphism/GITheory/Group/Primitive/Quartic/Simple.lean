module

public import GITheory.Group.Classification.Primitive
public import GITheory.Group.Height.Primitive.Natural
public import GITheory.Group.Primitive.Order
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# Automorphisms of a simple permutation section

A finite nonabelian simple group embedded in the symmetric group of
degree `d` admits a faithful primitive action of degree at most `d`.
Away from the natural alternating action the exponential order bound
for primitive groups gives a quadratic exponent for automorphisms.
In the natural action the exact outer order suffices. Degrees through
six use the elementary factorial bound, including the exceptional
automorphisms in degree six.
-/

namespace GI.Quartic

open Equiv Simple
open scoped Pointwise

/-- Rudio's separation theorem rules out intermediate invariant
equivalence relations for a primitive permutation action. -/
theorem primitive_of_preprimitive {X : Type*} [Finite X] [Nontrivial X]
    {H : Subgroup (Perm X)} (hp : MulAction.IsPreprimitive H X) :
    (RightAction.ofPerm H.subtype).Primitive := by
  refine ⟨?_,inferInstance,?_⟩
  · intro x y
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H x y
    refine ⟨g⁻¹,?_⟩
    change (g.val⁻¹)⁻¹ x = y
    rw [inv_inv]
    exact hg
  intro r hr
  by_cases hu : r = ⊤
  · exact Or.inr hu
  left
  apply bot_unique
  intro a b hab
  change a = b
  by_contra hne
  let B := {x | r a x}
  have hb : B ≠ Set.univ := by
    intro he
    have hall (x : X) : r a x := Set.eq_univ_iff_forall.mp he x
    exact hu (Setoid.eq_top_iff.mpr fun x y =>
      r.iseqv.trans (r.iseqv.symm (hall x)) (hall y))
  obtain ⟨g,ha,hb'⟩ := MulAction.IsPreprimitive.exists_mem_smul_and_notMem_smul (G := H)
    (Set.toFinite B) ⟨a,r.iseqv.refl a⟩ hb hne
  rw [Set.mem_smul_set_iff_inv_smul_mem] at ha hb'
  exact hb' (r.iseqv.trans ha (hr hab g))

private theorem alternating_aut {X : Type} [Fintype X] [DecidableEq X]
    (hx : 7 ≤ Nat.card X) :
    Nat.card (MulAut (alternatingGroup X)) ≤ 2 ^ (Nat.card X ^ 2) := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let A := alternatingGroup X
  have hi : Nat.card (inner A) ≤ Nat.card A :=
    Nat.card_le_card_of_surjective _ (MulAut.conj (G := A)).rangeRestrict_surjective
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner A),alternating_outer_card hx]
  refine (Nat.mul_le_mul_left _ hi).trans ?_
  rw [show A = alternatingGroup X from rfl,two_mul_nat_card_alternatingGroup,Nat.card_perm]
  rw [pow_two,pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

/-- A quadratic binary exponent for automorphisms, with no classification
hypothesis and no restriction on the embedding degree. -/
theorem simple_automorphisms {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] {d : ℕ} (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ 2 ^ (9409 * d^2) := by
  classical
  obtain ⟨X,_,H,hx,hp,⟨e⟩⟩ := hd.primitive
  let _ := Fintype.ofFinite X
  have : IsSimpleGroup H := e.symm.isSimpleGroup
  have : Group.IsPerfect H := Group.IsPerfect.ofSurjective
    (f := e.toMonoidHom) e.surjective
  have : Nontrivial X := by
    by_contra! h
    exact not_subsingleton H inferInstance
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  by_cases ha : 7 ≤ Nat.card X ∧ alternatingGroup X ≤ H
  · have he := Height.Primitive.even_range H.subtype
    rw [Subgroup.subtype_range] at he
    have heq : H = alternatingGroup X := le_antisymm he ha.2
    rw [heq]
    exact (alternating_aut ha.1).trans (Nat.pow_le_pow_right (by decide)
      ((Nat.pow_le_pow_left hx _).trans (Nat.le_mul_of_pos_left _ (by decide))))
  have hH : Nat.card H ≤ 2 ^ (97 * Nat.card X) := by
    by_cases h7 : 7 ≤ Nat.card X
    · rw [Nat.card_eq_fintype_card (α := X)]
      exact Primitive.order (primitive_of_preprimitive hp) (fun h => ha ⟨h7,h⟩)
    refine H.card_le_card_group.trans ?_
    rw [Nat.card_perm,pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have hu := aut_square (hH.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hx)))
  rwa [mul_pow,show (97:ℕ)^2 = 9409 by decide] at hu

end GI.Quartic
