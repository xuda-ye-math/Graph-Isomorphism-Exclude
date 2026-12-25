module

public import GIMachine.Quartic.Solvable.Selection.Lists

@[expose] public section

/-!
# The two bounded generator lists of a scalar stage

A completed decision and a continuing stage have distinct tags. A
restart writes the same list twice, while growth keeps the scalar
list and replaces only the layer list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open First.Labels

def state (B : Frame) (a e : List B.N.G) := pair (B.groupWord a) (B.groupWord e)
def stage (B : Frame) (X : B.N.Stage) := state B X.a X.e
def push (B : Frame) (a e : List B.N.G) := Codec.nat.put 1 ++ state B a e
def done (B : Frame) (d : B.N.Decision) := Codec.nat.put 0 ++ B.decision d

def move (B : Frame) (X : B.N.Stage) : X.Move → Bits
  | .done d => done B d
  | .grow Y _ _ => stageTag Y
  | .restart Y _ => stageTag Y
where
  stageTag (Y : B.N.Stage) := push B Y.a Y.e

def advance (B : Frame) (X : B.N.Stage) : X.Move → B.N.Stage
  | .done _ => X
  | .grow Y _ _ => Y
  | .restart Y _ => Y

private theorem continue_eq (B : Frame) (X : B.N.Stage) (m : X.Move) :
    (if field (move B X m) 0 = 0 then stage B X else afterFields (move B X m) 1) =
      stage B (advance B X m) := by
  cases m <;> simp only [move,move.stageTag,advance,done,push,stage,field_zero,
    Restrict.after_one,ite_true,one_ne_zero,ite_false]

theorem small (B : Frame) (X : B.N.Stage) :
    (stage B X).length ≤ 3 * Atom.Probe.space B.n (B.n * B.n) + 1 := by
  have bound (l : List B.N.G) (h : l.length ≤ Nat.card B.P * Nat.card B.P) :
      (B.groupWord l).length ≤ Atom.Probe.space B.n (B.n * B.n) := by
    apply Atom.Probe.list_size
    rw [List.length_map,← B.size,← Nat.card_eq_fintype_card]
    exact h
  rw [stage,state,pair_length]
  have := bound X.a X.lenA
  have := bound X.e X.lenE
  omega

variable {a e : ∀ i, List (F i).N.G} {X : ∀ i, (F i).N.Stage}

theorem push_word (ha : Gens Γ F a) (he : Gens Γ F e) :
    Word Γ (fun i => push (F i) (a i) (e i)) :=
  (Num.const Γ 1).put.append (writePair ha he)

theorem advance_word (m : ∀ i, (X i).Move)
    (hx : Word Γ (fun i => stage (F i) (X i)))
    (hm : Word Γ (fun i => move (F i) (X i) (m i))) :
    Word Γ (fun i => stage (F i) (advance (F i) (X i) (m i))) :=
  (Word.iteEq hm.headField (Num.const Γ 0) hx (hm.afterFields (Num.const Γ 1))).congr
    (fun i => continue_eq (F i) (X i) (m i))

structure Visible (Γ : Context α) (F : α → Frame) (X : ∀ i, (F i).N.Stage) : Prop where
  data : Data Γ F
  scalar : Gens Γ F (fun i => (X i).a)
  layer : Gens Γ F (fun i => (X i).e)

theorem Visible.read (h : Data Γ F) (hx : Word Γ (fun i => stage (F i) (X i))) :
    Visible Γ F X := ⟨h,(readPair hx).1,(readPair hx).2⟩

theorem Visible.reindex {β : Type} (h : Visible Γ F X) (e : β → α) :
    Visible (Γ.reindex e) (fun z => F (e z)) (fun z => X (e z)) :=
  ⟨h.data.reindex e,h.scalar.reindex e,h.layer.reindex e⟩

def Evaluator : Prop :=
  ∀ {α : Type} {Γ : Context α} {F : α → Frame} {X : ∀ i, (F i).N.Stage},
    Visible Γ F X → ∀ hn : ∀ i, 0 < (F i).N.dimension,
      Word Γ (fun i => move (F i) (X i) ((X i).step (hn i)))

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
