module

public import GITheory.Group.Services.Search.Prime

@[expose] public section

/-!
# Identifying the prime selected by the abstract search

The search uses the first prime divisor in increasing order. Its
result therefore depends only on the group element, independently
of the faithful domain that supplied the search bound.
-/

namespace GI.RAM.First.Atom

open GI.Service

theorem pick_find {X : Type*} (l : List X) (p : X → Prop) [DecidablePred p]
    (h : ∃ x ∈ l, p x) :
    (l.find? fun x => decide (p x)) = some (pick l p h).val :=
  (Option.some_get _).symm

theorem pick_prime (n m : ℕ) (hne : m ≠ 1)
    (h : ∃ p ∈ List.range n, Nat.Prime p ∧ p ∣ m) :
    (pick (List.range n) (fun p => Nat.Prime p ∧ p ∣ m) h).val = m.minFac := by
  have a := pick_find _ _ h
  obtain ⟨b,i,_,eq,first⟩ := List.find?_eq_some_iff_getElem.mp a
  rw [List.getElem_range] at eq
  rw [← eq]
  rw [← eq] at b
  obtain ⟨hp,hd⟩ := of_decide_eq_true b
  refine Nat.le_antisymm ?_ (Nat.minFac_le_of_dvd hp.two_le hd)
  by_contra! hlt
  have e := first m.minFac hlt
  rw [List.getElem_range, decide_eq_true (show m.minFac.Prime ∧ m.minFac ∣ m
    from ⟨Nat.minFac_prime hne,Nat.minFac_dvd m⟩)] at e
  contradiction

theorem primeOrder_eq {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (g : G) (hne : g ≠ 1) :
    (D.primeOrder g hne).val = g ^ (orderOf g / (orderOf g).minFac) := by
  have h : D.period g ≠ 1 := by rw [D.period_eq]; exact mt orderOf_eq_one_iff.mp hne
  unfold Domain.primeOrder
  dsimp only
  rw [binaryPow_eq,pick_prime _ _ h,D.period_eq]

end GI.RAM.First.Atom
