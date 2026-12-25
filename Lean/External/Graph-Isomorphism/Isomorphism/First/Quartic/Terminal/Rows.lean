module

public import Isomorphism.First.Quartic.Terminal.Grid
public import Isomorphism.First.Quartic.LabelCells.Prepare

@[expose] public section

/-!
# Selecting a target and the predecessor cache

A round keeps the whole input and a single vector of answers. The three
indices preceding these words are written in reverse nesting order.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.Terminal GI.RAM.Formula
open GI.Tables GI.Tables.Label.Frontier

variable {α : Type} {Γ : Context α}

structure ReadBoard (Γ : Context α) (T : α → Board) : Prop where
  header : Word Γ (fun i => (T i).D.header)
  p : Num Γ (fun i => (T i).D.B.p)
  m : Num Γ (fun i => (T i).m)
  W : Num Γ (fun i => (T i).W)
  count : Num Γ (fun i => 2 ^ (T i).m)
  matrix : Word Γ (fun i => grid (T i).D (T i).c)

theorem readBoard {T : α → Board} (h : Word Γ (fun i => (T i).base)) :
    ReadBoard Γ T := by
  obtain ⟨hd,rest⟩ := readPair h
  obtain ⟨hm,rest⟩ := readNat rest
  obtain ⟨hW,hc⟩ := readNat rest
  exact ⟨hd,(LabelCells.read_header (D := fun i => (T i).D) hd).1,hm,hW,
    twoPow hm hW (fun i => (T i).room),hc⟩

structure Round where
  T : Board
  x : Fin T.m
  z : Cache T.D.H T.m
  small : ∀ Y, Compact T.D.B.p (z Y)

def Round.input (J : Round) := Codec.nat.put J.x.val ++ pair J.T.base (J.T.memo J.z)

structure ReadRound (Γ : Context α) (J : α → Round) : Prop extends
    ReadBoard Γ (fun i => (J i).T) where
  row : Num Γ (fun i => (J i).x.val)
  cache : Word Γ (fun i => (J i).T.memo (J i).z)

theorem readRound {J : α → Round} (h : Word Γ (fun i => (J i).input)) :
    ReadRound Γ J := by
  obtain ⟨hx,rest⟩ := readNat h
  obtain ⟨hb,hz⟩ := readPair rest
  exact ⟨readBoard (T := fun i => (J i).T) hb,hx,hz⟩

structure Cell where
  J : Round
  Y : Finset (Fin J.T.m)

def Cell.input (A : Cell) := Codec.nat.put (address A.Y).val ++ A.J.input

def Cell.call (A : Cell) :=
  Label.Frontier.trial A.J.T.D.S A.J.T.D.B.r A.J.T.D.B.t A.J.T.D.B.hd A.J.T.c A.J.z A.J.x A.Y

structure Attempt where
  A : Cell
  y : Fin A.J.T.m

namespace Attempt

variable (q : Attempt)

def input := Codec.nat.put q.y.val ++ q.A.input

def flag := decide (q.y ∈ q.A.Y)

def data := [q.A.J.T.c q.A.J.x q.y, q.A.J.z (q.A.Y \ {q.y})]

theorem compact (z : Answer q.A.J.T.D.H) (h : z ∈ q.data) : Compact q.A.J.T.D.B.p z := by
  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact q.A.J.T.small _ _
  · exact q.A.J.small _

variable {t : α → Attempt}

theorem read (h : Word Γ (fun i => (t i).input)) :
    Num Γ (fun i => (t i).y.val) ∧
      Num Γ (fun i => (address (t i).A.Y).val) ∧ ReadRound Γ (fun i => (t i).A.J) := by
  obtain ⟨hy,h⟩ := readNat h
  obtain ⟨hY,h⟩ := readNat h
  exact ⟨hy,hY,readRound h⟩

theorem flag_word (h : Word Γ (fun i => (t i).input)) :
    Word Γ (fun i => [(t i).flag]) := by
  obtain ⟨hy,hY,d⟩ := read (t := t) h
  exact memberWord d.m d.count (Y := fun i => (t i).A.Y) (i := fun i => (t i).y) hY hy

theorem data_word (h : Word Γ (fun i => (t i).input)) (ok : ∀ i, (t i).flag = true) :
    Word Γ (fun i => pair (t i).A.J.T.D.header
      (First.Listed.Merge.stream (t i).A.J.T.D.S.base (t i).data)) := by
  obtain ⟨hy,hY,d⟩ := read (t := t) h
  have hj := eraseNum d.m d.count (Y := fun i => (t i).A.Y) (i := fun i => (t i).y)
    hY hy (fun i => of_decide_eq_true (ok i))
  have hc := First.Restrict.cell_word d.p d.m d.matrix d.row hy
  have hz := First.Listed.Merge.entry_word d.p d.cache hj
  apply writePair d.header
  refine ((Num.const Γ 2).put.append (hc.append hz)).congr (fun i => ?_)
  rw [grid_get,Board.memo_get,First.Listed.Merge.stream_eq]
  simp only [data,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil]
  rfl

end Attempt

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
