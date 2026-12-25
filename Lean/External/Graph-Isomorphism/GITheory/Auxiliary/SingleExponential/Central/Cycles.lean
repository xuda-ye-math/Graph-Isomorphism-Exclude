module

public import GITheory.Auxiliary.SingleExponential.Central.Carmichael

@[expose] public section

/-!
# Three-cycle generators with a common ordered pair of letters

The generators are the products of one fixed transposition with the
spokes at its second endpoint. The same subgroup contains that fixed
transposition times every transposition, so it contains all three-cycles.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Equiv.Perm Subgroup

variable {X : Type*} [DecidableEq X] {a b c d : X}

abbrev Point (a b : X) := {i : X // i ≠ a ∧ i ≠ b}

theorem separate (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    Commute (swap a b) (swap c d) := by
  rw [Commute,SemiconjBy,mul_swap_eq_swap_mul,swap_apply_of_ne_of_ne hca hcb,
    swap_apply_of_ne_of_ne hda hdb]

theorem involution (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    (swap a b * swap c d) ^ 2 = 1 := by
  rw [(separate hca hcb hda hdb).mul_pow,pow_two,pow_two,swap_mul_self,swap_mul_self,mul_one]

variable [Fintype X] (hab : a ≠ b)

include hab in
theorem count_points : Fintype.card (Point a b) + 2 = Nat.card X := by
  let s := Finset.univ.erase b
  have e : Point a b ≃ (s.erase a) := Equiv.subtypeEquivRight fun x => by simp [s]
  rw [Nat.card_eq_fintype_card,Fintype.card_congr e,Fintype.card_coe,
    show (s.erase a).card + 2 = (s.erase a).card + 1 + 1 from rfl,
    Finset.card_erase_add_one (show a ∈ s by simp [s,hab])]
  simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ b)

def cycle (hab : a ≠ b) (i : Point a b) : alternatingGroup X :=
  ⟨swap a b * swap b i.val,mem_alternatingGroup.mpr
    (by rw [sign_mul,sign_swap hab,sign_swap i.property.2.symm]; simp)⟩

theorem cycle_cube (i : Point a b) : cycle hab i ^ 3 = 1 := by
  have h : IsThreeCycle (swap a b * swap b i.val) := by
    rw [swap_comm a b]
    exact isThreeCycle_swap_mul_swap_same hab.symm i.property.2.symm i.property.1.symm
  exact Subtype.ext (h.orderOf ▸ pow_orderOf_eq_one (swap a b * swap b i.val))

theorem cycle_pair (i j : Point a b) (hne : i ≠ j) :
    (cycle hab i * cycle hab j) ^ 2 = 1 := by
  apply Subtype.ext
  change (swap a b * swap b i.val * (swap a b * swap b j.val)) ^ 2 = 1
  rw [mul_swap_eq_swap_mul (swap a b) b i.val,swap_apply_right,
    swap_apply_of_ne_of_ne i.property.1 i.property.2,mul_assoc,swap_mul_self_mul]
  exact involution hab.symm i.property.2.symm j.property.1
    (fun e => hne (Subtype.ext e.symm))

theorem relations : Relations (cycle hab) := ⟨cycle_cube hab,cycle_pair hab⟩

private theorem spoke {H : Subgroup (Perm X)} (h : ∀ i, (cycle hab i).val ∈ H)
    (x : X) (hx : x ≠ b) : swap a b * swap b x ∈ H := by
  by_cases e : x = a
  · rw [e,swap_comm b a,swap_mul_self]
    exact H.one_mem
  exact h ⟨x,e,hx⟩

omit [Fintype X] in
private theorem two_swaps {H : Subgroup (Perm X)} (s : Perm X) {x y z w : X}
    (h : s * swap x y ∈ H) (k : s * swap z w ∈ H) : swap x y * swap z w ∈ H := by
  simpa only [mul_inv_rev,swap_inv,mul_assoc,inv_mul_cancel_left] using H.mul_mem (H.inv_mem h) k

private theorem anchor {H : Subgroup (Perm X)} (h : ∀ i, (cycle hab i).val ∈ H)
    (x y : X) (hxy : x ≠ y) : swap a b * swap x y ∈ H := by
  by_cases hx : x = b
  · subst x
    exact spoke hab h y hxy.symm
  by_cases hy : y = b
  · subst y
    rw [swap_comm x b]
    exact spoke hab h x hxy
  have sx := spoke hab h x hx
  have sy := spoke hab h y hy
  have hz := H.mul_mem sx (two_swaps _ sy sx)
  rw [mul_assoc,← mul_assoc (swap b x),swap_comm b y,swap_mul_swap_mul_swap hy hxy.symm] at hz
  exact hz

theorem generated : closure (Set.range (cycle hab)) = ⊤ := by
  let H := (closure (Set.range (cycle hab))).map (alternatingGroup X).subtype
  have h (i) : (cycle hab i).val ∈ H :=
    mem_map_of_mem _ (subset_closure (Set.mem_range_self i))
  rw [eq_top_iff,← alternatingGroup.closure_isThreeCycles_eq_top,closure_le]
  intro g hg
  change g.val.IsThreeCycle at hg
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < g.val.support.card by rw [hg.card_support]; decide)
  have hn := hg.nodup_iff_mem_support.mpr hx
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have hv : g.val ∈ H := by
    rw [hg.eq_swap_mul_swap_iff_mem_support.mpr hx]
    exact two_swaps _ (anchor hab h _ _ hn.1.1) (anchor hab h _ _ hn.2.1)
  obtain ⟨u,hu,he⟩ := hv
  exact (show u = g from Subtype.ext he) ▸ hu

end GI.Auxiliary.SingleExponential.Central
