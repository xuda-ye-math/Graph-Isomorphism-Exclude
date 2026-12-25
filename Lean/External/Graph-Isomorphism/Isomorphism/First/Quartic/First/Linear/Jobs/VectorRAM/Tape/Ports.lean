module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Tape.Replay
public import Isomorphism.First.Quartic.Ordinary.Layers.Options
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Framed calls and returns

A running state has a leading direction bit, a framed payload and
the stack as a suffix. A stack frame stores the return tag and the
data saved at the call. On an empty stack the completed answer remains
unchanged. This supplies the padding transitions used by replay.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Formula.Context α}

open GI.RAM.First.Image GI.RAM.First.Labels

variable {u v : α → Bits} {l : α → Script}

def header (tag : Bool) (x : Bits) := tag :: frame x

abbrev call := header false
abbrev back := header true

theorem header_length (tag : Bool) (x : Bits) : (header tag x).length = 2*x.length+2 := by
  rw [header,List.length_cons,frame_length]

theorem write (tag : Bool) (h : Word Γ u) : Word Γ (fun i => header tag (u i)) :=
  (Word.bit Γ tag).append (h.length.put.append h)

theorem flag {tag : α → Bool} (h : Word Γ (fun i => tag i :: u i)) :
    Word Γ (fun i => [tag i]) ∧ Word Γ u := by
  refine ⟨?_,h.drop (Num.const Γ 1)⟩
  apply (h.iteTop (Word.bit Γ true) (Word.bit Γ false)).congr
  intro i
  cases ht : tag i <;> rfl

theorem leading (h : Word Γ u) : Num Γ (fun i => bit ((u i).headD false = true)) := by
  apply (h.iteTop (Word.bit Γ true) (Word.const Γ [])).length.congr
  intro i
  cases ht : (u i).headD false with
  | false => rw [bit_false (by decide : ¬ false = true)]; rfl
  | true => rw [bit_true rfl]; rfl

theorem read {tag : α → Bool} (h : Word Γ (fun i => header (tag i) (u i) ++ v i)) :
    Word Γ (fun i => [tag i]) ∧ Word Γ u ∧ Word Γ v := by
  have a := flag (u := fun i => pair (u i) (v i)) (tag := tag) h
  exact ⟨a.1,readPair a.2⟩

structure Ports where
  enter : Relation
  resume : Relation

namespace Ports

variable (p : Ports)

def Returns (x s : Bits) (l : Script) (v : Bits) : Prop :=
  (s = [] ∧ l = [] ∧ v = back x) ∨
    ∃ t y r w, s = header t y ++ r ∧ v = w ++ r ∧ p.resume (t :: pair y x) l w

def step : Relation := fun u l v =>
  (∃ x s w, u = call x ++ s ∧ v = w ++ s ∧ p.enter x l w) ∨
  (∃ x s, u = back x ++ s ∧ p.Returns x s l v)

theorem stay (x : Bits) : p.step (back x) [] (back x) :=
  .inr ⟨x,[],(List.append_nil _).symm,.inl ⟨rfl,rfl,rfl⟩⟩

theorem start {x v : Bits} {l : Script} (h : p.enter x l v) (s : Bits) :
    p.step (call x ++ s) l (v ++ s) := .inl ⟨x,s,v,rfl,rfl,h⟩

theorem pop {tag : Bool} {x y v : Bits} {l : Script}
    (h : p.resume (tag :: pair y x) l v) (s : Bits) :
    p.step (back x ++ (header tag y ++ s)) l (v ++ s) :=
  .inr ⟨x,_,rfl,.inr ⟨tag,y,s,v,rfl,rfl,h⟩⟩

end Ports

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

