module

public import GIMachine.Quartic.Solvable.Selection.FieldMove
public import GIMachine.Quartic.Solvable.Inspect.Interface

@[expose] public section

/-!
# Complete selection step on numbered data

Inspection can either return a decision immediately or certify the
field branch. The latter certificate is used only to justify the
subgroup bounds. The machine tests the presence bit of the answer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

section

variable (B : Frame) (X : B.N.Stage) (hn : 0 < B.N.dimension)

def checked :=
  let _ := X.normalA
  B.inspect hn X.a X.commutes

theorem stop {d : B.N.Decision} (hs : checked B X hn = some d) :
    X.step hn = .done d := by
  have := X.normalA
  exact B.inspect_stop hn X.a X.commutes Dispatch.Frame.Stage.Move.done
    (fun _hd => X.onField hn) hs

theorem proceed (hs : checked B X hn = none) :
    ∃ hd : IsDomain (B.N.algebra X.A), let _ := hd; X.step hn = X.onField hn := by
  have := X.normalA
  exact B.inspect_next hn X.a X.commutes Dispatch.Frame.Stage.Move.done
    (fun _hd => X.onField hn) hs

theorem short_iff (o : Option B.N.Decision) :
    (B.inspectBits o).length = 1 ↔ o = none := by
  cases o with
  | none => exact iff_of_true rfl rfl
  | some d => cases d <;> simp [Frame.inspectBits,Frame.decision,Codec.nat_length]

theorem stopped (hs : ¬checked B X hn = none) :
    Codec.nat.put 0 ++ (B.inspectBits (checked B X hn)).drop 1 = move B X (X.step hn) := by
  cases he : checked B X hn with
  | none => exact (hs he).elim
  | some d =>
    rw [stop B X hn he]
    rfl

end

theorem step (ev : Evaluates) (av : Multiplicative.Available) (ins : Inspect.Available) :
    Evaluator := by
  intro α Γ F X h hn
  have : ∀ i, (listGroup (X i).a).Normal := fun i => (X i).normalA
  let o := fun i => checked (F i) (X i) (hn i)
  have w : Word Γ (fun i => (F i).inspectBits (o i)) :=
    ins h.data hn (fun i => (X i).a) (fun i => (X i).commutes) h.scalar
  have test : Num Γ (fun i => bit (o i = none)) :=
    (bit_eq_num w.length (Num.const _ 1)).congr
      (fun i => congrArg bit (propext (short_iff (F i) (o i))))
  apply cases_word test
  · let u := @Subtype.val α (fun i => o i = none)
    have yes (j : {i // o i = none}) := proceed (F j.val) (X j.val) (hn j.val) j.property
    choose hd he using yes
    apply (field_word ev av (h.reindex u) (fun j => hn j.val)).congr
    intro j
    exact congrArg (move (F j.val) (X j.val)) (he j).symm
  · let u := @Subtype.val α (fun i => ¬o i = none)
    apply ((Num.const _ 0).put.append ((w.reindex u).drop (Num.const _ 1))).congr
    intro j
    exact stopped (F j.val) (X j.val) (hn j.val) j.property

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
