module

public import Isomorphism.LogSquared.CoordinateRAM.Counter

@[expose] public section

/-! # One comparison and at most one rank subtraction per letter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native.Ranks
namespace DigitRead

variable {s : α → Cursor}

theorem tick (h : Readable Γ s) : Word Γ (fun i => encode (s i).advance) := by
  have m := h.left.sub (Num.const Γ 1)
  apply cases_word (P := fun i => (s i).hit) (hit h)
  · let e := @Subtype.val α (fun i => (s i).hit)
    have hz := boundedBinary ((zeros h).reindex e) (h.rank.reindex e) (fun z => z.property)
    let v := fun z => Cursor.mk ((s (e z)).left - 1) ((s (e z)).need - 1)
      ((s (e z)).rank - (s (e z)).zeros)
    have ready : Readable (Γ.reindex e) v :=
      ⟨m.reindex e,(h.need.sub (Num.const Γ 1)).reindex e,(h.rank.reindex e).sub hz⟩
    apply ready.word.congr
    intro z
    rw [Cursor.advance,ite_eq_left (show (s z.val).zeros ≤ (s z.val).rank from z.property)]
  · let e := @Subtype.val α (fun i => ¬(s i).hit)
    let v := fun z => Cursor.mk ((s (e z)).left - 1) (s (e z)).need (s (e z)).rank
    have ready : Readable (Γ.reindex e) v := ⟨m.reindex e,h.need.reindex e,h.rank.reindex e⟩
    apply ready.word.congr
    intro z
    rw [Cursor.advance,ite_eq_right (show ¬(s z.val).zeros ≤ (s z.val).rank from z.property)]

theorem decreases (s : Cursor) : (encode s.advance).length ≤ (encode s).length := by
  unfold Cursor.advance
  split <;> simp only [encode,List.length_append,Codec.nat_length,List.length_nil] <;> omega

theorem space (s : Cursor) (j : ℕ) : (encode (Cursor.advance^[j] s)).length ≤ (encode s).length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (decreases _).trans ih

end DigitRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
