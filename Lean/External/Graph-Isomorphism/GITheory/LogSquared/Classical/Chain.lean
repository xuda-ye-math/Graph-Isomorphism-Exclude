module

public import GITheory.LogSquared.Classical.Lift
public import GITheory.LogSquared.Classical.Trivial
public import GITheory.LogSquared.Classical.Index

@[expose] public section

/-!
# An induction invariant for the covector descent

When the translation subgroup acts nontrivially, the same vector
works both for the pair alone and for a full group entering this
pair at index q^(j+1)-1. Otherwise the full action is trivial.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module

universe v

def Chain (p : ℕ) (ι : Type) (F K : Type*) [Fintype ι] [DecidableEq ι]
    [Field F] [Field K] : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (P : Pair ι F K V), ∃ x : V, x ≠ 0 ∧ ∃ n, Covered (P.images x) n ∧
      Route p (Nat.card F) (Fintype.card ι+1) (finrank K V) n ∧
      (P.Active → Route p (Nat.card F) (Fintype.card ι+1) (finrank K V)
        ((Nat.card F^(Fintype.card ι+1)-1)*n))

variable {p : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

theorem start (p : ℕ) (F K : Type*) [Field F] [Fintype F] [Field K] : Chain.{v} p Unit F K := by
  intro V _ _ _ _ P
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have h : Covered (P.images x) (Nat.card F) := by
    have hb := Covered.all (fun u : Unit → F => P.images x (u,1))
    rw [Fintype.card_fun,Fintype.card_unit,pow_one,← Nat.card_eq_fintype_card] at hb
    apply hb.pull id
    rintro ⟨u,a⟩
    exact ⟨u,by rw [Subsingleton.elim a 1]; rfl⟩
  have hq : 0 < Nat.card F := Nat.card_pos
  refine ⟨x,hx,_,h,.stop finrank_pos ?_,fun _ => .stop finrank_pos ?_⟩
  · simpa only [pow_one] using Nat.pow_le_pow_right hq (show 1 ≤ 3 by decide)
  rw [Fintype.card_unit]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (pow_succ (Nat.card F) 2).symm.le

theorem Chain.full (h : Chain.{v} p ι F K)
    (ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V)) :
    ∃ x : V, x ≠ 0 ∧ ∃ n, Covered (images ρ x) n ∧
      Route p (Nat.card F) (Fintype.card ι+1) (finrank K V) n := by
  obtain ⟨x,hx,n,hn,_,he⟩ := h V (Pair.ofFull ρ)
  by_cases ha : (Pair.ofFull ρ).Active
  · exact ⟨x,hx,_,entrance ρ hn,he ha⟩
  exact ⟨x,hx,1,Covered.singleton x (fun a => by rw [images,inactive ρ ha]; rfl),
    .stop finrank_pos (Nat.pow_pos Nat.card_pos)⟩

omit [Fintype F] [Nonempty ι] [FiniteDimensional K V] [Nontrivial V] in
theorem Pair.ignore (P : Pair ι F K V) (ha : ¬ P.Active) {x : V} {n : ℕ}
    (h : Covered (Natural.images P.linear x) n) : Covered (P.images x) n := by
  apply h.pull id
  rintro ⟨u,a⟩
  exact ⟨a,by_contra fun hn => ha ⟨u,P.linear a x,hn⟩⟩

end GI.LogSquared.Classical.Natural
