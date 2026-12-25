module

public import GIMachine.Graph.Rooted.Formula.Iterate
public import GIMachine.First.Restrict.Suffix

@[expose] public section

/-!
# A bounded branch for formulas

The true branch may read an element at index i with a proof that
the index is valid. Its program is selected before the input value.
-/

namespace GI.RAM.Formula

variable {α : Type} {Γ : Context α} {m n : α → ℕ} {f g : α → Bits}

theorem Word.whenLt (hm : Num Γ m) (hn : Num Γ n)
    (positive : Word (Γ.reindex (@Subtype.val α (fun x => m x < n x)))
      (fun x => f x.val)) (negative : Word Γ g) :
    Word Γ (fun x => if m x < n x then f x else g x) := by
  let d := fun x => m x + 1 - n x
  have test : Num Γ d := (hm.add (Num.const _ 1)).sub hn
  apply test.ones.stage
  intro L
  let M : Layout (Γ.reindex (@Subtype.val α (fun x => m x < n x))) :=
    ⟨L.reg,L.dst,L.base,L.below,L.output,L.apart⟩
  obtain ⟨p,b,hb,yes⟩ := positive M
  obtain ⟨q,c,hc,no⟩ := negative L
  refine ⟨.branch (.empty L.base) (.seq (clear L.base) p) (.seq (clear L.base) q),_,
    ((((Poly.const 2).mul Poly.input).add (Poly.const 3)).add hb).add hc,?_⟩
  intro s x t h le
  have done := clear_exec (s.set L.base (ones (d x))) L.base _ (State.set_here ..)
  rw [State.set_set,s.set_eq (h.free _ le_rfl)] at done
  have spec : Test.eval (s.set L.base (ones (d x))) (.empty L.base) = true ↔ m x < n x := by
    simp [Test.eval,← List.length_eq_zero_iff,d,Nat.sub_eq_zero_iff_le]
  by_cases hx : m x < n x
  · rw [ite_eq_left hx]
    have ready : Ready M s ⟨x,hx⟩ t := ⟨h.read,h.bound,h.free⟩
    have run := yes s ⟨x,hx⟩ t ready
    exact (RunsTo.choose_yes (spec.mpr hx) (done.within.seq run)).mono (by omega)
  · rw [ite_eq_right hx]
    have fail := Bool.eq_false_iff.mpr (mt spec.mp hx)
    exact (RunsTo.choose_no fail (done.within.seq (no s x t h))).mono (by omega)

end GI.RAM.Formula
