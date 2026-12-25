module

public import GIMachine.Quartic.Affine.Height.Trials.Space
public import GIMachine.Quartic.Affine.Height.Trials.Child
public import GIMachine.Quartic.Affine.Height.Rates.Screen

@[expose] public section

/-!
# The decision bits for an unrestricted trial

Group orders and the cutoff stay in binary. Only a degree bounded by
the remaining trial count is returned in unary. The residual order
test prevents a call on a trivial group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node

open Formula Image GI.RAM.Quartic
open GI.RAM.First.Affine.Chart.Locate.Branch (limit_word)

variable {α : Type} {Γ : Context α} (order : Orders) (f : α → Node)
    (hn : Num Γ (fun a => (f a).v.n)) (hw : Word Γ (fun a => (f a).word))

include order hn hw

theorem screen :
    Num Γ (fun a => bit (f a).descend) ∧ Num Γ (fun a => bit (f a).enumerate) ∧
    Shown Γ (fun a => (f a).lower) (fun a => (f a).residual.val) := by
  have hg := generators f hw
  have ht := maximal_list f hn hg
  have hr := residual_list f hn ht
  have size := order (fun a => (f a).v) (fun a => (f a).s) hn hg
  have small := order (fun a => (f a).v) (fun a => (f a).t) hn ht
  have last := order (fun a => (f a).lower) (fun a => (f a).residual.val) hn hr
  have hd : Num Γ (fun a => (f a).degree) :=
    GI.RAM.First.Quartic.Inflation.Affine.Height.degree size (fuel f hw)
  have matched : Num Γ (fun a => bit (0 < (f a).degree)) :=
    (bit_not (bit_isZero hd)).congr fun _ => congrArg bit (propext Nat.pos_iff_ne_zero.symm)
  have big : Num Γ (fun a => bit (f a).large) :=
    (bit_not (Binary.le small (limit_word hd))).congr fun _ => congrArg bit (propext not_le)
  have nontrivial : Num Γ (fun a => bit (1 < (f a).lower.D.order (f a).residual.val)) :=
    (bit_not (Binary.le last (Binary.ofNum (Num.const Γ 1)))).congr
      fun _ => congrArg bit (propext not_le)
  exact ⟨bit_and matched (bit_and big nontrivial),bit_and matched (bit_not big),hr⟩

theorem advance_word : Word Γ (fun a => (f a).advance.word) := by
  obtain ⟨flag,_,hr⟩ := screen order f hn hw
  apply cases_word flag
  · let e := @Subtype.val α fun a => (f a).descend
    have next := child_list (fun a => f (e a)) (hn.reindex e) (fun a => a.property)
      (Word.reindex hr e)
    have k := ((fuel f hw).reindex e).sub (Num.const _ 1)
    apply (k.put.append next).congr
    intro a
    rw [advance,dite_eq_left a.property]
    rfl
  · let e := @Subtype.val α fun a => ¬ (f a).descend
    apply (hw.reindex e).congr
    intro a
    rw [advance,dite_eq_right a.property]
    rfl

theorem iterate : Word Γ (fun a => (advance^[(f a).k] (f a)).word) := by
  let atStep := fun a j => advance^[j] (f a)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => (atStep z.1 z.2).word)
  have number : Num Δ (fun z => (atStep z.1 z.2).v.n) :=
    (hn.pull Prod.fst some (fun _ _ => rfl)).congr fun z => ((f z.1).fixed_degree z.2).symm
  have state : Word Δ (fun z => (atStep z.1 z.2).word) := Word.input Δ none
  refine Word.iterate (v := fun a j => (atStep a j).word) hw (fuel f hw) ?_
    (room f hw hn) (fun a j _ => (f a).word_length j)
  apply (advance_word order (fun z => atStep z.1 z.2) number state).congr
  intro z
  dsimp only [atStep]
  rw [Function.iterate_succ_apply']

end GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node
