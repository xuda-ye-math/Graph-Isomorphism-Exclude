module

public import GIReduce.Graph.PayloadReply
public import GITheory.Group.Sift.Rebuild

@[expose] public section

/-!
# Compression on the actual paired permutation records

Membership is computed on the disjoint union of both domains. The tighter
output bound uses the injectivity of the first action on the generated
subgroup. The input list may contain repeated generators.
-/

namespace GI.Graph.Payload

variable (w : Payload)

def points : List (Fin w.p ⊕ Fin w.x) :=
  (List.finRange w.p).map Sum.inl ++ (List.finRange w.x).map Sum.inr

theorem points_full (z : Fin w.p ⊕ Fin w.x) : z ∈ w.points := by
  cases z <;> simp [points]

def pairAction : RightAction (PermPair w.p w.x) (Fin w.p ⊕ Fin w.x) :=
  RightAction.ofPerm (Equiv.Perm.sumCongrHom _ _)

theorem pairAction_injective : Function.Injective w.pairAction.toPerm := by
  rw [pairAction, RightAction.toPerm_ofPerm]
  exact Equiv.Perm.sumCongrHom_injective

def member := Sift.fastMember w.pairAction w.points

theorem member_correct : MembershipSpec w.member :=
  Sift.fastMember_correct _ w.pairAction_injective _ w.points_full

def compress (xs : w.Items) : w.Items := compressWith w.member xs

theorem compress_exact (xs : w.Items) : listGroup (w.compress xs) = listGroup xs :=
  listGroup_compressWith w.member_correct xs

theorem compress_short (hf : w.FaithfulFirst) (xs : w.Items) (he : listGroup xs ≤ listGroup w.body.1) :
    (w.compress xs).length ≤ w.p * w.p := by
  have hsize : 2 ^ (w.compress xs).length ≤ Nat.card (listGroup xs) := by
    rw [← w.compress_exact xs]
    exact compressWith_order w.member_correct xs
  let first : (listGroup xs) → Equiv.Perm (Fin w.p) := fun x => x.val.1
  have inj : Function.Injective first := by
    intro a b h
    exact Subtype.ext (hf _ (he a.property) _ (he b.property) h)
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    _ ≤ Nat.card (listGroup xs) := hsize
    _ ≤ Nat.card (Equiv.Perm (Fin w.p)) := Nat.card_le_card_of_injective first inj
    _ = w.p.factorial := by rw [Nat.card_perm, Nat.card_fin]
    _ ≤ w.p ^ w.p := Nat.factorial_le_pow _
    _ ≤ (2 ^ w.p) ^ w.p := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := (pow_mul ..).symm

theorem compress_answer (hf : w.FaithfulFirst) (xs : w.Items)
    (he : listGroup xs = w.answer) :
    listGroup (w.compress xs) = w.answer ∧ (w.compress xs).length ≤ w.p * w.p :=
  ⟨(w.compress_exact xs).trans he, w.compress_short hf xs (he ▸ inf_le_left)⟩

end GI.Graph.Payload
