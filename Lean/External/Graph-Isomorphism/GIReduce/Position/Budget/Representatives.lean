module

public import GITheory.Position.Budget.Rows
public import GIReduce.Position.Batches.Transversal

@[expose] public section

/-!
# Computing left cosets for mixed tests

Orbit search on a quotient only needs the membership predicate. Taking
inverses gives one representative for every set rL. Search stops at the
first stable stage, with a row-specific bound on the number of stages.
-/

namespace GI.Position.BudgetTest

open Batches WreathAction

universe v

variable {S : Type*} [Group S] {A X : Type v} [Group A] [DecidableEq A] [DecidableEq X]
  (f : S →* Wreath A X) (r : Row X)

def accepts (g : S) : Bool :=
  decide ((∀ x ∈ r.1, (f g).outer x = x ∧ (f g).base x = 1) ∧
    (∀ x ∈ r.2.1, (f g).outer x = x ∧ (f g).base x = 1) ∧
    ∀ x ∈ r.2.2, (f g).outer x = x)

theorem accepts_iff (g : S) : accepts f r g = true ↔ g ∈ kernel f r := by
  simp only [accepts,decide_eq_true_eq,kernel,test,Subgroup.mem_inf,lock_iff,mem_dual]

def effective : Subgroup S where
  carrier := {g | accepts f r g}
  one_mem' := (accepts_iff f r _).mpr (kernel f r).one_mem
  mul_mem' ha hb := (accepts_iff f r _).mpr
    ((kernel f r).mul_mem ((accepts_iff f r _).mp ha) ((accepts_iff f r _).mp hb))
  inv_mem' ha := (accepts_iff f r _).mpr ((kernel f r).inv_mem ((accepts_iff f r _).mp ha))

theorem effective_eq : effective f r = kernel f r := Subgroup.ext (accepts_iff f r)

def cap (n t : ℕ) := (2^t * n)^(r.1.card + r.2.1.card) * n^r.2.2.card

def representatives (s : List S) (n t : ℕ) : List S :=
  (tails (effective f r) (accepts f r) (fun _ => Iff.rfl) s (cap r n t)).map (·⁻¹)

variable (s : List S) (n t : ℕ)

theorem complete [Finite S] [Finite X] (hs : listGroup s = ⊤) (hn : n = Nat.card X)
    (hl : ∀ i, Nat.card (localMap f i).range ≤ 2^t) (g : S) :
    ∃ a ∈ representatives f r s n t, a⁻¹*g ∈ kernel f r := by
  subst n
  have hi : (effective f r).index ≤ cap r (Nat.card X) t := by
    rw [effective_eq]
    exact index_test f _ _ _ hl
  obtain ⟨b,hb,h⟩ := (tails_spec (effective f r) (accepts f r) (fun _ => Iff.rfl) s _ hs hi).2 g⁻¹
  refine ⟨b⁻¹,List.mem_map_of_mem hb,?_⟩
  rw [effective_eq] at h
  simpa only [mul_inv_rev,inv_inv] using (kernel f r).inv_mem h

theorem tails_nodup (L : Subgroup S) (b : S → Bool) (h : ∀ z, b z = true ↔ z ∈ L)
    (s : List S) (k : ℕ) :
    ((tails L b h s k).map ((cosets L).act (QuotientGroup.mk 1))).Nodup := by
  let := cosetEq L b h
  dsimp only [tails]
  cases he : Tables.Bounded.representatives (cosets L) (QuotientGroup.mk 1) s k with
  | none => simp
  | some rs =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨_,m,rfl,_⟩ := Tables.Bounded.search_success (n := 0) he (by simp [Sift.stages])
      exact Sift.stages_nodup _ _ _ _

theorem representatives_nodup :
    ((representatives f r s n t).map (fun a => (QuotientGroup.mk a : S ⧸ kernel f r))).Nodup := by
  rw [← effective_eq,representatives,List.map_map]
  have he : (fun a : S => (QuotientGroup.mk a : S ⧸ effective f r)) ∘ (·⁻¹) =
      (cosets (effective f r)).act (QuotientGroup.mk 1) :=
    funext fun g => (cosets_apply _ g).symm
  rw [he]
  exact tails_nodup _ _ _ _ _

theorem representatives_length [Finite S] :
    (representatives f r s n t).length ≤ (kernel f r).index := by
  classical
  let := Fintype.ofFinite (S ⧸ kernel f r)
  have hd := representatives_nodup f r s n t
  have hc := List.toFinset_card_of_nodup hd
  rw [List.length_map] at hc
  rw [← hc,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

end GI.Position.BudgetTest
