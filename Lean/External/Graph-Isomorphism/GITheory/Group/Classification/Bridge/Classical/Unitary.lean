module

public import GITheory.Group.Classification.Bridge.Classical.Closure
public import GITheory.Group.Unitary.Projective
public import Mathlib.Algebra.CharP.CharAndCard

@[expose] public section

/-!
# The native unitary witness

Recover the characteristic and the nonidentity involution from the
field cardinality. In these coordinates the conjugate transpose is
exactly the transpose of the entrywise power in the native model.
-/

namespace GI.Simple.ClassicalBridge

open Matrix

variable {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
  {p f n : ℕ} {K : Type} [Field K] [Finite K]

theorem power_moved {q : ℕ} (hq : 2 ≤ q) (hk : Nat.card K = q ^ 2) :
    ∃ z : K, z ^ q ≠ z := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  refine ⟨u,fun he => ?_⟩
  have he' : u ^ (q-1) = 1 := by
    apply mul_right_cancel (b := u)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),show u ^ q = u from Units.ext he,one_mul]
  have hle := orderOf_le_of_pow_eq_one (by omega) he'
  rw [hu,Nat.card_units,hk] at hle
  have : q < q ^ 2 := by nlinarith
  omega

theorem unitary (hp : p.Prime) (hf : 1 ≤ f) (hk : Nat.card K = (p ^ f) ^ 2)
    (h : Nonempty (T ≃* projective (Subgroup.closure
      {g : GL (Fin n) K | g.val.det = 1 ∧
        (g.val.map (· ^ (p ^ f)))ᵀ * g.val = 1}))) :
    ProjectiveUnitary.{_,0} T := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP K p := charP_of_card_eq_prime_pow
    (show Fintype.card K = p ^ (f * 2) by rw [← Nat.card_eq_fintype_card,hk,pow_mul])
  let _ : StarRing K :=
    { star := iterateFrobenius K p f
      star_involutive := by
        intro x
        change (x ^ (p ^ f)) ^ (p ^ f) = x
        rw [← pow_mul,← pow_two,← hk,Nat.card_eq_fintype_card,FiniteField.pow_card]
      star_mul := fun x y => (map_mul (iterateFrobenius K p f) x y).trans (mul_comm _ _)
      star_add := map_add (iterateFrobenius K p f) }
  have hq : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  refine ⟨n,K,inferInstance,inferInstance,inferInstance,power_moved hq hk,?_⟩
  refine matrix_center_quotient (specialUnitaryGroup (Fin n) K).subtype Subtype.val_injective
    (fun g => g.det = 1 ∧ (g.map (· ^ (p ^ f)))ᵀ * g = 1) ?_ h
  intro g
  have hm : g ∈ Set.range (specialUnitaryGroup (Fin n) K).subtype ↔
      g ∈ specialUnitaryGroup (Fin n) K :=
    ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hx => ⟨⟨g,hx⟩,rfl⟩⟩
  rw [hm,mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',and_comm]
  rfl

end GI.Simple.ClassicalBridge
