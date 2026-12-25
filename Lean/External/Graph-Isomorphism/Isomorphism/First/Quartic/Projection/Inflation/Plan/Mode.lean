module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Packet
public import GIMachine.First.Quartic.Projection.Inflation.Plan.Width

@[expose] public section

/-!
# Computing the tag for a selected normal interval

A successful bounded enumeration takes precedence. The remaining
three possibilities are determined by the stable commutator cut
and by the ordinary derived inclusion. The selection proofs and
vector-space data require no extra input fields.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Plan

open Formula First GI.Faithful GI.Faithful.Layer
open First.Image (bit_eq)
open First.Quartic.Inflation.Plan

section Tag

variable {d cap : ℕ} {J : TopBase d} {B U : Slice J}

def branch (cap : ℕ) (B U : Slice J) : Bits :=
  letI := (B.cut U).leTest B
  letI := U.leTest (B.derived U)
  if B.width U ≤ cap then [false,false]
  else if (B.cut U).group ≤ B.group then [false,true]
  else if U.group ≤ (B.derived U).group then [true,true]
  else [true,false]

theorem branch_eq (hb : J.cover.denominator ≤ B.group) (z : B.Selected (.full J)) :
    branch cap B z.node.upper = tag (Inflated.choose cap B hb z) := by
  rcases z with ⟨n,hs⟩
  by_cases hw : B.width n.upper ≤ cap
  · simp only [branch, Inflated.choose, ite_eq_left hw, dite_eq_left hw, tag]
  cases hs with
  | solvable hs =>
    have hl := (B.cut_iff n.upper).mpr hs
    simp only [branch, Inflated.choose, ite_eq_right hw, dite_eq_right hw, ite_eq_left hl, tag]
  | remaining hs =>
    have hl : ¬(B.cut n.upper).group ≤ B.group :=
      fun h => hs B.group B.normal le_rfl n.strict ((B.cut_iff n.upper).mp h)
    simp only [branch, Inflated.choose, ite_eq_right hw, dite_eq_right hw, ite_eq_right hl]
    split <;> rfl

theorem tag_length (m : Inflated.Mode cap B U) : (tag m).length = 2 := by
  cases m with
  | basic m => cases m <;> rfl
  | vector => rfl
  | chief => rfl

end Tag

variable {α : Type} {Γ : Context α} {d cap : α → ℕ} {J : ∀ a, TopBase (d a)}
    {B U : ∀ a, Slice (J a)}

theorem branch_word (h : First.Quartic.Inflation.Plan.Data Γ J)
    (hb : Given Γ B) (hu : Given Γ U) (hle : ∀ a, (B a).group ≤ (U a).group)
    (hc : Num Γ cap) :
    Word Γ (fun a => branch (cap a) (B a) (U a)) := by
  have hw := width_test h.degree hb hu hle hc
  have hl := h.included (h.cut hb hu) hb
  have hp := h.included hu (h.derived hb hu)
  apply (Word.iteEq hw (Num.const Γ 1) (Word.const Γ [false,false])
    (Word.iteEq hl (Num.const Γ 1) (Word.const Γ [false,true])
      (Word.iteEq hp (Num.const Γ 1) (Word.const Γ [true,true])
        (Word.const Γ [true,false])))).congr
  intro a
  classical
  simp only [bit_eq, branch]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem tag_word (h : First.Quartic.Inflation.Plan.Data Γ J)
    (hb : Given Γ B) (lo : ∀ a, (J a).cover.denominator ≤ (B a).group)
    (z : ∀ a, (B a).Selected (.full (J a))) (hu : Given Γ (fun a => (z a).node.upper))
    (hc : Num Γ cap) :
    Word Γ (fun a => tag (Inflated.choose (cap a) (B a) (lo a) (z a))) :=
  (branch_word h hb hu (fun a => (z a).node.strict.le) hc).congr
    (fun a => branch_eq (lo a) (z a))

end GI.RAM.QuarticProjection.Inflation.Plan
