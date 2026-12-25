module

public import GIMachine.First.Atom.Extract.Agreement
public import GIMachine.First.Atom.Extract.Loop

@[expose] public section

/-!
# Faithful atom search from visible normal pieces

The only parameter beyond the visible data is the uniform compiler
for a normal piece. The descent, both terminal branches and the
selection of the exact representative use verified word formulas.
-/

namespace GI.RAM.First.Atom

open Formula Image Extract

variable {α : Type} {Γ : Context α}

theorem Extract.Task.result (hp : PieceComputer) (t : α → Task)
    (hn : Num Γ (fun a => (t a).v.n)) (hw : Word Γ (fun a => (t a).word)) :
    Word Γ (fun a => (t a).serialize ((t a).v.D.faithfulAtom (t a).gens (t a).generates).val) := by
  let k := fun a => (t a).v.n ^ 2
  let u := fun a => (t a).walk (k a)
  have hk : Num Γ k := (hn.mul hn).congr (fun _ => (pow_two _).symm)
  have hd : Num Γ (fun a => (u a).v.n) := hn.congr (fun a => ((t a).degree (k a)).symm)
  have hw' := Task.walk_word hp t hn hw hk
  exact (Task.answer_word hp u hd hw').congr (fun a => (t a).faithful)

theorem extract (hp : PieceComputer) (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hn : Num Γ (fun a => (v a).n)) (hg : PermList Γ (fun a => (s a).map (v a).act)) :
    Scan.Table Γ (fun a => (v a).act ((v a).D.faithfulAtom (s a) (hs a)).val) :=
  Task.result hp (fun a => { v := v a, gens := s a, generates := hs a }) hn hg

end GI.RAM.First.Atom
