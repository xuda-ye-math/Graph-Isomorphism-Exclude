module

public import GIMachine.Quartic.Solvable.Selection.Stage
public import GIMachine.Quartic.Solvable.Selection.Chief
public import GIMachine.Quartic.Solvable.Selection.Central

@[expose] public section

/-!
# The restart and growth alternatives on a chief section

Testing the chosen generators for commutation produces exactly the
branch used by the semantic algorithm. The other branch appends the
section to the current layer and compresses the result.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open GI.FiniteAlgebra.Solvable Subgroup

def chief (B : Frame) (X : B.N.Stage) (s : List B.N.G) :=
  if B.N.commutingTest s then push B s s else push B X.a (B.N.compact (X.e ++ s))

section

variable (B : Frame) (X : B.N.Stage) (hn : 0 < B.N.dimension)

theorem chief_eq (s : List B.N.G) (hl : s.length ≤ Nat.card B.P * Nat.card B.P)
    [(listGroup s).Normal] (hc : listGroup s ≤ X.C)
    (h : ∀ _ : X.A.Normal, ChiefStep X.A (listGroup s)) :
    move B X (X.onChief hn s hl hc h) = chief B X s := by
  unfold Dispatch.Frame.Stage.onChief chief
  dsimp only
  split <;> rfl

theorem small_eq (d : List B.N.G) [(listGroup d).Normal] (ha : X.A < listGroup d)
    (hc : listGroup d ≤ X.C) (hi : X.A.relIndex (listGroup d) ≤ B.N.dimension ^ 2) :
    move B X (X.onSmallLayer hn d ha hc hi) = chief B X (B.N.chiefRows X.a d) := by
  unfold Dispatch.Frame.Stage.onSmallLayer
  dsimp only
  have hA : (listGroup X.a).Normal := X.normalA
  have hN : (listGroup (B.N.chiefRows X.a d)).Normal := (B.N.chief_spec X.a d hi ha).choose
  apply chief_eq

end

variable {X : ∀ i, (F i).N.Stage} {s : ∀ i, List (F i).N.G}

theorem chief_word (ev : Evaluates) (h : Visible Γ F X) (hs : Gens Γ F s) :
    Word Γ (fun i => chief (F i) (X i) (s i)) := by
  have test := commutingTest ev h.data hs
  have joined := (h.layer.append hs).compact h.data.degree
  apply (Word.iteEq test (Num.const _ 1) (push_word hs hs) (push_word h.scalar joined)).congr
  intro i
  simp only [bit_eq,chief]

theorem small_word_of_layer (ev : Evaluates) (h : Visible Γ F X) (hs : Gens Γ F s)
    (hi : ∀ i, (X i).A.relIndex (listGroup (s i)) ≤ (F i).N.dimension ^ 2) :
    Word Γ (fun i => chief (F i) (X i) ((F i).N.chiefRows (X i).a (s i))) :=
  chief_word ev h (chiefRows h.data h.scalar hs hi)

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
