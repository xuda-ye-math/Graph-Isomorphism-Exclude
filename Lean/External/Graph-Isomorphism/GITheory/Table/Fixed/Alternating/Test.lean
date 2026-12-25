module

public import GITheory.Table.Fixed.Alternating.BoundedOrbit
public import GITheory.Group.Simple.Alternating

@[expose] public section

/-!
# Recognizing a three-cycle without coordinates

At natural degree at least nine the conjugacy class of a three-cycle
has size at most the cube of that degree. For an element of order
three, the centralizer reaches the three-cycle size exactly when
the element is a three-cycle.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Alternating GI.Tables.Label.Decode

variable {G : Type} [Group G] [DecidableEq G] {v d : ℕ} (s : List G)

def test (v d order : ℕ) (g : G) : Bool :=
  if g ^ 3 = 1 ∧ g ≠ 1 then
    match bounded (conjugate G) g s (d ^ 3) (d ^ 3) with
    | none => false
    | some l => decide (centralSize v 1 * l.length ≤ 2 * order)
  else false

variable [Finite G] (hs : listGroup s = ⊤) (hv : 9 ≤ v) (hd : v ≤ d)
  (e : G ≃* Alt v)

include hs hv in
theorem sound (g : G) (h : test s v d (Nat.card G) g = true) : (e g).val.IsThreeCycle := by
  rw [test] at h
  split at h
  · rename_i ho
    split at h
    · contradiction
    rename_i l hl
    have hc := conjugates s _ g hs hl
    have hn : 0 < l.length := Nat.pos_of_ne_zero fun he => by
      rw [he,mul_zero] at hc
      exact (Nat.card_pos (α := G)).ne' hc
    apply threeCycle_of_card (by rw [Nat.card_fin]; omega)
    · rw [e.orderOf_eq]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime ho.1 ho.2
    rw [Nat.card_fin,← centralizer_card_equiv e g]
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_assoc,← hc]
    exact of_decide_eq_true h
  contradiction

include hs hv hd in
theorem accepts (g : G) (hg : (e g).val.IsThreeCycle) :
    test s v d (Nat.card G) g = true := by
  have ho : orderOf g = 3 := (e.orderOf_eq g).symm.trans
    ((Subgroup.orderOf_coe (e g)).symm.trans hg.orderOf)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let z : Sample G d := ⟨s,hs,g,v,hv,hd,e,hg⟩
  have hl : (Sift.stages (conjugate G) g s (d ^ 3)).length ≤ d ^ 3 := by
    have h := z.length
    rw [Sample.triples,List.length_map] at h
    exact h
  have he := (bounded_some (conjugate G) g s (d ^ 3)).mpr ⟨hl,rfl⟩
  have hc := conjugates s _ g hs he
  have ht := three_cycle_card (by rw [Nat.card_fin]; omega) (e g) hg
  rw [Nat.card_fin,← centralizer_card_equiv e g] at ht
  rw [test,ite_eq_left (orderOf_eq_prime_iff.mp ho),he]
  apply decide_eq_true
  rw [← ht,Nat.mul_assoc,← hc]

end GI.Tables.Fixed.Recognition
