module

public import GIMachine.First.Affine.Chart.Locate.Budget
public import GIMachine.First.Affine.Chart.Locate.Child
public import GIMachine.First.Affine.Chart.Locate.Order

@[expose] public section

/-!
# Iterating the candidate state

The current bound is the first field and the remaining word is the
counted list of generators. The degree stays available across every
step, even though the current abstract group changes.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate.Frame

open Formula Image Atom

variable {α : Type} {Γ : Context α} (f : α → Frame)

theorem bound_num (hw : Word Γ (fun a => (f a).word)) :
    Num Γ (fun a => (f a).d) :=
  hw.headField.congr fun _ => field_zero _ _

theorem generators (hw : Word Γ (fun a => (f a).word)) :
    PermList Γ (fun a => (f a).s.map (f a).v.act) :=
  (hw.afterFields (Num.const Γ 1)).congr fun _ => Restrict.after_one _ _

theorem capacity_num (hn : Num Γ (fun a => (f a).v.n))
    (hw : Word Γ (fun a => (f a).word)) : Num Γ (fun a => (f a).capacity) := by
  have m := Probe.length (fun a => (f a).v) (fun a => (f a).s) (generators f hw)
  exact ((bound_num f hw).add (Num.const Γ 1)).add
    (Probe.space_num hn (m.add (power hn 2)))

theorem advance_word (maximal : MaximalComputer) (stable : StableComputer)
    (branch : BranchComputer) (hn : Num Γ (fun a => (f a).v.n))
    (hw : Word Γ (fun a => (f a).word)) :
    Word Γ (fun a => (f a).advance.word) := by
  let v := fun a => (f a).v
  let s := fun a => (f a).s
  let hs := fun a => (f a).hs
  let d := fun a => (f a).d
  let hm := fun a => (f a).hm
  let : ∀ a, Nontrivial (v a).G := fun a => (hm a).nontrivial
  have hd := bound_num f hw
  have hg := generators f hw
  have ht := maximal v s hs hn hg
  have flag : Num Γ (fun a => bit (f a).Big) := branch v s hs d hm hn hg hd ht
  apply cases_word flag
  · let e := @Subtype.val α (fun a => (f a).Big)
    have h := child_list (fun a => f (e a)) (fun a => a.property)
      (hn.reindex e) stable (ht.reindex e)
    apply (((hd.reindex e).sub (Num.const _ 1)).put.append h).congr
    intro a
    dsimp only
    rw [advance,dite_eq_left a.property]
    rfl
  · apply (hw.reindex (@Subtype.val α (fun a => ¬(f a).Big))).congr
    intro a
    rw [advance,dite_eq_right a.property]
    rfl

theorem run (maximal : MaximalComputer) (stable : StableComputer)
    (branch : BranchComputer) (hn : Num Γ (fun a => (f a).v.n))
    (hw : Word Γ (fun a => (f a).word)) :
    Word Γ (fun a => (advance^[(f a).d] (f a)).word) := by
  let step := fun a i => advance^[i] (f a)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => (step z.1 z.2).word)
  have hs : Num Δ (fun z => (step z.1 z.2).v.n) := by
    apply (hn.pull Prod.fst some (fun _ _ => rfl)).congr
    exact fun z => ((f z.1).unchanged z.2).symm
  have old : Word Δ (fun z => (step z.1 z.2).word) := Word.input Δ none
  refine Word.iterate (v := fun a i => (step a i).word)
    hw (bound_num f hw) ?_ (capacity_num f hn hw) (fun a i _ => (f a).word_size i)
  apply (advance_word (fun z => step z.1 z.2) maximal stable branch hs old).congr
  intro z
  dsimp only [step]
  rw [Function.iterate_succ_apply']

end GI.RAM.First.Affine.Chart.Locate.Frame
