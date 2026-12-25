module

public import GIReduce.Position.Budget.Representatives
public import GITheory.Position.Budget.Action

@[expose] public section

/-!
# Generator lists for all test subgroups

Use the same row-specific quotient search as the recursive dialogue.
The stabilizer of the identity coset is the exact test subgroup.
-/

namespace GI.Position.BudgetTest

open Batches WreathAction Tables

universe v
variable {S : Type*} [Group S] {A X : Type v} [Group A] [DecidableEq A] [DecidableEq X]
  (f : S →* Wreath A X) (r : Row X) (s : List S) (n t : ℕ)

def generators : List S :=
  let L := effective f r
  let := cosetEq L (accepts f r) (fun _ => Iff.rfl)
  Sift.schreierList (cosets L) (QuotientGroup.mk 1) s
    (tails L (accepts f r) (fun _ => Iff.rfl) s (cap r n t))

theorem generators_length [Finite S] :
    (generators f r s n t).length ≤ (kernel f r).index * (2*s.length) := by
  have h := representatives_length f r s n t
  rw [representatives,List.length_map] at h
  dsimp only [generators]
  rw [Sift.schreierList_length]
  exact Nat.mul_le_mul_right _ h

theorem generated [Finite S] [Finite X] (hs : listGroup s = ⊤) (hn : n = Nat.card X)
    (hl : ∀ i, Nat.card (localMap f i).range ≤ 2^t) :
    listGroup (generators f r s n t) = kernel f r := by
  let L := effective f r
  let := cosetEq L (accepts f r) (fun _ => Iff.rfl)
  have hi : L.index ≤ cap r n t := by
    rw [hn,show L = kernel f r from effective_eq f r]
    exact index_test f _ _ _ hl
  let ρ := cosets L
  let x := (QuotientGroup.mk 1 : S ⧸ L)
  have hb : GI.FiniteAlgebra.Transport.Small ρ (cap r n t) (listGroup s) x := by
    intro u _
    let := Fintype.ofFinite (S ⧸ L)
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hi
    exact u.card_le_univ.trans hi
  obtain ⟨rs,hr⟩ := hb.representatives
  have he : ρ.stabilizer x = L := by
    ext g
    change ρ.act x g = x ↔ _
    simpa only [RightAction.act_one,inv_one,mul_one] using cosets_iff L g 1
  have hv := Bounded.schreier_correct (Bounded.representatives_valid hr).2
  rw [he,hs,top_inf_eq] at hv
  change listGroup (Sift.schreierList ρ x s
    ((Bounded.representatives ρ x s (cap r n t)).getD [])) = _
  rw [hr,Option.getD_some,hv]
  exact effective_eq f r

end GI.Position.BudgetTest
