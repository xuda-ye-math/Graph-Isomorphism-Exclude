module

public import GIReduce.Table.SingleExponential.Projected
public import GIReduce.Bound.Ordinary.Units
public import GITheory.Bound.LogSquared.Arithmetic

@[expose] public section

/-!
# From a projected matching question to a compact intersection

Saturate both cosets before the conversion. An exact answer upstairs
then supplies the full preimage required by the projected dialogue.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Matching
open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    (H : Hint d R μ)

abbrev Script (d : ℕ) (α : Type) := Query (fun j : Internal d => j.Reply) α
abbrev Replies (d : ℕ) := ∀ j : Internal d, j.Reply

variable (w : Call d r n G k) (f : Replies d)

def send : Script d w.val.Reply :=
  let a := H.request w.val w.small
  .charge (H.fee w.val w.small r.operation + a.conversionFee r.operation)
    (.ask a.internal fun z => .done (H.recover w.val w.small (a.extract z)))

theorem send_correct
    (hf : ∀ j ∈ (send H w).requests f, j.Good (f j)) :
    Projected s μ w.val ((send H w).run f) := by
  let a := H.request w.val w.small
  have h := a.extract_good _ (hf a.internal (List.mem_singleton_self _))
  exact ⟨H.recover_preimage w.val w.small _ h,H.compact w.val w.small _⟩

def exponent (op : ℕ) :=
  max (GI.Faithful.Ordinary.Table.exponent op) (14*(16+op)) + 1

theorem send_work :
    (send H w).localCost f ≤ (w.val.measure R)^exponent r.operation := by
  have h := (H.request w.val w.small).conversionFee_bound r.operation
  have hb := h.trans (Nat.pow_le_pow_left (H.measure w.val w.small) _)
  rw [← pow_mul] at hb
  simp only [send,Query.localCost,Nat.add_zero]
  exact Tables.Size.plus ((by decide : 2 ≤ 16).trans (w.val.problem.min_measure _))
    (H.fee_bound w.val w.small _) hb

theorem send_shape (he : w.val.extra.degree = 0)
    (j : Internal d) (hj : j ∈ (send H w).requests f) :
    j.Compact ∧ j.degree ≤ d + d*s + d ∧ j.measure ≤ (d+d*s+d+2)^5 := by
  have hj' : j = (H.request w.val w.small).internal := List.mem_singleton.mp hj
  subst j
  let a := H.request w.val w.small
  have hd : a.sourceDegree ≤ d + d*s + d := by
    change w.val.problem.q + w.val.problem.q * s + (w.val.problem.q + w.val.problem.q * w.val.extra.degree) ≤ _
    simp only [he,Nat.mul_zero,Nat.add_zero]
    exact Nat.add_le_add (Nat.add_le_add w.small.blocks (Nat.mul_le_mul_right _ w.small.blocks)) w.small.blocks
  exact ⟨a.numbered.internal_compact _ _ _ _ _ _ _ _,hd,
    (a.numbered.internal_length a.collapse a.relations a.relations_spec a.classBound
      a.left a.right a.left_full a.right_full).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hd _) _)⟩

end GI.LogSquared.Matching
end
