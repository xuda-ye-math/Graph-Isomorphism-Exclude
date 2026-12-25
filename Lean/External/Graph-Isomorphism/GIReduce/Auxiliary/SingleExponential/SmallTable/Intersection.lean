module

public import GIReduce.Bound.Small.Faithful
public import GIReduce.Table.Entries

@[expose] public section

/-!
# Intersection using only the faithful permutation degree

The local groups on the numbered letters are trivial. At a letter
the test compares its two inverse images. The returned generators
come from the equality traversal and its original compression.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Tables.SingleExponential

open GI.Faithful GI.Position GI.Position.Batches

namespace Letters

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

def slots := (Wreath.blockMap Unit (Fin s)).comp R.action

theorem injective : Function.Injective (slots R) :=
  fun _ _ h => R.injective (congrArg Wreath.outer h)

def anchors : Domain (slots R) (Fin s × Unit) :=
  Domain.regularDomain (injective R) (List.finRange _) [()] List.mem_finRange (by simp)

theorem compare (i : Fin s) (g h : G) :
    (anchors R).action.act ((anchors R).anchor i) g =
      (anchors R).action.act ((anchors R).anchor i) h ↔
    (R.action g)⁻¹ i = (R.action h)⁻¹ i :=
  ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e (Subsingleton.elim _ _)⟩

variable (a b : GeneratorCoset G)

def meet : Answer G :=
  let _ := R.injective.decidableEq
  Equalizer.intersect (anchors R) (Positions.numbers s) ⟨a,b⟩

theorem meet_exact :
    (GeneratorCoset.interpret (meet R a b)).solutions = a.solutions ∩ b.solutions := by
  let _ := R.injective.decidableEq
  exact Equalizer.intersect_exact (anchors R) (Positions.numbers s) ⟨a,b⟩ (injective R)

theorem meet_size (z : GeneratorCoset G) (hz : meet R a b = some z) :
    z.generators.length ≤ s ^ 2 := by
  let _ := R.injective.decidableEq
  exact (Positions.short (anchors R) (Positions.numbers s) ⟨a,b⟩
    R.action R.injective hz).trans_eq (by rw [Nat.card_fin])

def answer (q : Question d G) : q.Reply :=
  meet (q.problem.group (addAuxiliary R q.extra)) q.problem.left q.problem.right

theorem good (q : Question d G) : q.Good s (answer R q) :=
  ⟨meet_exact _ _ _,meet_size _ _ _⟩

end Letters

end GI.Tables.SingleExponential
