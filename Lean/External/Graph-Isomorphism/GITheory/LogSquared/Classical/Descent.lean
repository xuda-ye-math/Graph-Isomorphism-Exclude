module

public import GITheory.LogSquared.Classical.Chain

@[expose] public section

/-!
# The two branches of the special linear descent

The induction constructs an index set for each dimension. This keeps
the first coordinate distinguished throughout the proof, with a
single reindexing at the outermost level.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module

universe v
variable {p : ℕ} [Fact p.Prime] {F K : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem advance (hp : (p : K) ≠ 0) (h : Chain.{v} p ι F K) :
    Chain.{v} p (Unit ⊕ ι) F K := by
  intro V _ _ _ _ P
  have hj : 2 ≤ Fintype.card (Unit ⊕ ι) := by
    rw [Fintype.card_sum,Fintype.card_unit]
    have := Fintype.card_pos (α := ι)
    omega
  by_cases ha : P.Active
  · obtain ⟨v,y,hy⟩ := ha
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero (α := F))
    have hf : coordinate (ι := ι) l ≠ 0 := fun hn => zero_ne_one (α := ZMod p) (by
      have he := coordinate_one (ι := ι) hl
      rw [hn] at he
      exact he)
    obtain ⟨hw,hd⟩ := P.drop hp hy hf
    let _ : Nontrivial (P.nextSpace l) := Submodule.nontrivial_iff_ne_bot.mpr hw
    obtain ⟨x,hx,n,hn,hr,_⟩ := h _ (P.child l)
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
    refine ⟨x.val,fun he => hx (Subtype.ext he),_,P.lift hl hn,?_,fun _ => ?_⟩
    · exact .step hj hd (Nat.le_mul_of_pos_left _ hpow) ht
    rw [← mul_assoc]
    exact .step hj hd le_rfl ht
  obtain ⟨x,hx,n,hn,hr⟩ := h.full P.linear
  refine ⟨x,hx,n,P.ignore ha hn,.free ?_,fun he => (ha he).elim⟩
  rw [Fintype.card_sum,Fintype.card_unit,add_comm]
  exact hr

theorem build (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hp : (p : K) ≠ 0) (j : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι),
      Fintype.card ι = j+1 ∧ Chain.{v} p ι F K := by
  induction j with
  | zero => exact ⟨Unit,inferInstance,inferInstance,inferInstance,Fintype.card_unit,start p F K⟩
  | succ j ih =>
    obtain ⟨ι,_,_,_,hi,h⟩ := ih
    exact ⟨Unit ⊕ ι,inferInstance,inferInstance,inferInstance,
      by rw [Fintype.card_sum,Fintype.card_unit,hi,add_comm],advance hp h⟩

end GI.LogSquared.Classical.Natural
