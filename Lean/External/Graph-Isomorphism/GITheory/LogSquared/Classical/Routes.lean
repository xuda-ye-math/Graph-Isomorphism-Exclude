module

public import GITheory.LogSquared.Classical.Orbit

@[expose] public section

/-!
# Orbit accounting for a specified vector

The invariant is pointwise, so the choice of a nonzero vector can
be postponed until after the last pass.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module

variable {p : ℕ} {F K V : Type*} [Field F] [Fintype F] [Field K]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

def Accounted (p : ℕ) (P : Pair ι F K V) (x : V) : Prop :=
  ∃ n, Covered (P.images x) n ∧
      Route p (Nat.card F) (Fintype.card ι+1) (finrank K V) n ∧
      (P.Active → Route p (Nat.card F) (Fintype.card ι+1) (finrank K V)
        ((Nat.card F^(Fintype.card ι+1)-1)*n))

theorem base (p : ℕ) (P : Pair Unit F K V) (x : V) : Accounted p P x := by
  have h : Covered (P.images x) (Nat.card F) := by
    have hb := Covered.all (fun u : Unit → F => P.images x (u,1))
    rw [Fintype.card_fun,Fintype.card_unit,pow_one,← Nat.card_eq_fintype_card] at hb
    apply hb.pull id
    rintro ⟨u,a⟩
    exact ⟨u,by rw [Subsingleton.elim a 1]; rfl⟩
  have hq : 0 < Nat.card F := Nat.card_pos
  refine ⟨_,h,.stop finrank_pos ?_,fun _ => .stop finrank_pos ?_⟩
  · simpa only [pow_one] using Nat.pow_le_pow_right hq (show 1 ≤ 3 by decide)
  rw [Fintype.card_unit]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (pow_succ (Nat.card F) 2).symm.le

theorem Accounted.full {ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V)}
    {x : V} (h : Accounted p (Pair.ofFull ρ) x) :
    ∃ n, Covered (images ρ x) n ∧
      Route p (Nat.card F) (Fintype.card ι+1) (finrank K V) n := by
  obtain ⟨n,hn,_,he⟩ := h
  by_cases ha : (Pair.ofFull ρ).Active
  · exact ⟨_,entrance ρ hn,he ha⟩
  exact ⟨1,Covered.singleton x (fun a => by rw [images,inactive ρ ha]; rfl),
    .stop finrank_pos (Nat.pow_pos Nat.card_pos)⟩

theorem Accounted.skip (P : Pair (Unit ⊕ ι) F K V) (ha : ¬ P.Active)
    {x : V} (h : Accounted p (Pair.ofFull P.linear) x) : Accounted p P x := by
  obtain ⟨n,hn,hr⟩ := h.full
  refine ⟨n,P.ignore ha hn,.free ?_,fun he => (ha he).elim⟩
  rw [Fintype.card_sum,Fintype.card_unit,add_comm]
  exact hr

variable [Fact p.Prime] [Algebra (ZMod p) F] {l : Dual (ZMod p) F}

omit [Nontrivial V] in
theorem Accounted.ascend (P : Pair (Unit ⊕ ι) F K V) (ha : P.Active)
    (hp : (p : K) ≠ 0) (hl : l 1 = 1)
    {x : P.nextSpace l} (h : Accounted p (P.child l) x) : Accounted p P x.val := by
  have hj : 2 ≤ Fintype.card (Unit ⊕ ι) := by
    rw [Fintype.card_sum,Fintype.card_unit]
    have := Fintype.card_pos (α := ι)
    omega
  obtain ⟨v,y,hy⟩ := ha
  have hf : coordinate (ι := ι) l ≠ 0 := fun hn => zero_ne_one (α := ZMod p) (by
    have he := coordinate_one (ι := ι) hl
    rw [hn] at he
    exact he)
  obtain ⟨_,hd⟩ := P.drop hp hy hf
  obtain ⟨n,hn,hr,_⟩ := h
  have ht : Route p (Nat.card F) (Fintype.card (Unit ⊕ ι))
      (finrank K (P.nextSpace l)) n := by
    rw [Fintype.card_sum,Fintype.card_unit,add_comm]
    exact hr
  have hq : 2 ≤ Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hpow : 1 ≤ Nat.card F^(Fintype.card (Unit ⊕ ι)+1)-1 := by
    have hi := Nat.pow_le_pow_right (show 0 < Nat.card F by omega)
      (show 1 ≤ Fintype.card (Unit ⊕ ι)+1 by omega)
    rw [pow_one] at hi
    omega
  refine ⟨_,P.lift hl hn,?_,fun _ => ?_⟩
  · exact .step hj hd (Nat.le_mul_of_pos_left _ hpow) ht
  rw [← mul_assoc]
  exact .step hj hd le_rfl ht

end GI.LogSquared.Classical.Natural

