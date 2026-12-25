module

public import GIMachine.First.Quartic.Impose.Select

@[expose] public section

/-!
# Filling the stack of conjunctions

Each conjunction is a right fold beginning with the ambient group.
The last operand on its stack is the acting subgroup, so the answer
lies in that subgroup even for an empty list of further conditions.
-/

namespace GI.RAM.First.Quartic.Impose

open Formula Restrict GI.Tables GI.Faithful

def frames {p : ℕ} (l : List (Cell p)) :=
  l.reverse.flatMap (fun z => Driver.frame ((cellCodec p).put z))

def packed {p : ℕ} (z : Cell p) (l : List (Cell p)) :=
  Driver.frame (frames l ++ Driver.frame ((cellCodec p).put z))

structure Request where
  p : ℕ
  m : ℕ
  z : Cell p
  lists : Fin m → Fin m → List (Cell p)

namespace Request

variable (x : Request)

def input := Codec.nat.put x.p ++ ((cellCodec x.p).put x.z ++ cellLists x.lists)

def trials := (List.finRange x.m).flatMap fun i =>
  (List.finRange x.m).flatMap fun j => packed x.z (x.lists i j)

def output := Codec.nat.put x.p ++ (Codec.nat.put x.m ++ x.trials)

end Request

def read (p : ℕ) (w : Bits) (i : ℕ) :=
  let r := vectorSuffix (dropCell p) w i
  before r (dropCell p r)

theorem read_eq {p : ℕ} (l : List (Cell p)) (i : Fin l.length) :
    read p ((cellCodec p).list.put l) i.val = (cellCodec p).put (l.get i) := by
  have h := (skips_cell p).record l.get [] i
  rw [List.append_nil] at h
  change read p ((cellCodec p).list.put (List.ofFn l.get)) i.val = _ at h
  rwa [List.ofFn_get] at h

section

variable {α : Type} {Γ : Context α} {p : α → ℕ} {l : ∀ a, List (Cell (p a))}
    {i : α → ℕ} {w : α → Bits}

theorem range_word {m : α → ℕ} (hm : Num Γ m) {f : (a : α) → Fin (m a) → Bits}
    (h : Word (Γ.bindFin m) (fun z => f z.1 z.2)) :
    Word Γ (fun a => (List.finRange (m a)).flatMap (f a)) :=
  (Word.tabulateFin hm (f := f) h).congr (fun _ => by rw [List.ofFn_eq_map,List.flatMap_def])

theorem read_word (hp : Num Γ p) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun a => read (p a) (w a) (i a)) := by
  have h := skipCells_word hp hw hi
  exact before_word h (dropCell_word hp h)

theorem frames_word (hp : Num Γ p) (hl : Word Γ (fun a => (cellCodec (p a)).list.put (l a))) :
    Word Γ (fun a => frames (l a)) := by
  have hn : Num Γ (fun a => (l a).length) :=
    hl.headField.congr (fun a => field_zero ..)
  have items := read_word hp.lift hl.lift (Num.index Γ)
  have chunk := (Word.tabulate' hn (Listed.Pack.frame_word items).reverse).reverse
  refine chunk.congr fun a => ?_
  let f := fun i => (Driver.frame (read (p a) ((cellCodec (p a)).list.put (l a)) i)).reverse
  rw [Meet.produce_list f (l a) (fun z => (Driver.frame ((cellCodec (p a)).put z)).reverse)
    (fun j => congrArg (fun b => (Driver.frame b).reverse) (read_eq (l a) j))]
  exact Listed.Pack.reverse_flat (l a) (fun z => Driver.frame ((cellCodec (p a)).put z))

theorem packed_word {z : ∀ a, Cell (p a)} (hp : Num Γ p)
    (hz : Word Γ (fun a => (cellCodec (p a)).put (z a)))
    (hl : Word Γ (fun a => (cellCodec (p a)).list.put (l a))) :
    Word Γ (fun a => packed (z a) (l a)) :=
  Listed.Pack.frame_word ((frames_word hp hl).append (Listed.Pack.frame_word hz))

end

theorem Request.transform : Labels.Transform Request.input Request.output := by
  intro α Γ e h
  let m := fun a => (e a).m
  let p := fun a => (e a).p
  have both := Labels.readNat (n := p)
    (x := fun a => (cellCodec (p a)).put (e a).z ++ cellLists (e a).lists) h
  have hp := both.1
  have ht := (dropCell_word hp both.2).congr (fun a => skips_cell _ (e a).z (cellLists (e a).lists))
  have hz := (before_word both.2 ht).congr (fun _ => before_append ..)
  have hm : Num Γ m := ht.headField.congr (fun _ => field_zero ..)
  let n := fun a : Σ a, Fin (m a) => m a.1
  let f := fun a : Σ a, Fin (m a) => (e a.1).lists a.2
  have hsel := select_word ((hp.liftFin m).liftFin n) ((hm.liftFin m).liftFin n)
    ((ht.liftFin m).liftFin n) ((Num.finIndex Γ m).liftFin n) (Num.finIndex (Γ.bindFin m) n)
  have hc := hsel.congr (fun a => select_eq (e a.1.1).lists a.1.2 a.2)
  have hcell := packed_word (Γ := (Γ.bindFin m).bindFin n) (p := fun a => p a.1.1) (l := fun a => f a.1 a.2) (z := fun a => (e a.1.1).z)
    ((hp.liftFin m).liftFin n) ((hz.liftFin m).liftFin n) hc
  have hrow := range_word (hm.liftFin m) (f := fun a j => packed (e a.1).z (f a j)) hcell
  exact hp.put.append (hm.put.append (range_word hm
    (f := fun a i => (List.finRange (m a)).flatMap fun j => packed (e a).z ((e a).lists i j)) hrow))

end GI.RAM.First.Quartic.Impose
