module

public import GIE.Groups.Packet

@[expose] public section

/-! # The cross-comparison has two constant branches -/

noncomputable section
namespace GIE.Groups

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces GIE.Cores

open GIE.Lists GIE.Trees
open GIE.Search GI.Recovery

variable (L : Port) (R : CoprimeSolver) {l c : ℕ} (S : Backend.Tables l)

namespace Packet

def input (a : Packet) := pair a.X.input a.Y.input
def cost (a : Packet) := max a.plan.t (L.price a.plan.b)
def value (a : Packet) := (bijection a.r a.s).option.put a.witness

theorem read {f : α → Packet} (h : Word Γ (fun i => (f i).input)) :
    Side.Given Γ (fun i => (f i).X) ∧ Side.Given Γ (fun i => (f i).Y) :=
  ⟨Side.read (readPair h).1,Side.read (readPair h).2⟩

theorem equal_bit : Condition input equal := by
  intro α Γ f h
  obtain ⟨a,b⟩ := read (f := f) h
  exact Truth.num a.size b.size

theorem active_bit : Condition input active := by
  intro α Γ f h
  obtain ⟨a,b⟩ := read (f := f) h
  exact (Truth.num a.size b.size).both (Truth.less (.const _ 0) a.size)

theorem send : Transform (fun i : Subtype active => i.val.input)
    (fun i => (free (unpack i)).input) := by
  intro α Γ f w
  have v : Word Γ (fun i => (diag (unpack (f i))).input) :=
    w.congr (fun i => congrArg input (unpack_diag (f i)).symm)
  obtain ⟨a,b⟩ := read (f := fun i => diag (unpack (f i))) v
  have h : Search.Known Γ (fun i => unpack (f i)) := ⟨a.plan,a.size,a.edge,b.edge⟩
  refine writePair h.write (Board.make h.size h.size ?_)
  exact (Num.const _ 0).congr fun _ => (bit_false id).symm

theorem value_live (u : Room) : (diag u).value = (free u).encoded := by
  rw [value,live]
  change (bijection u.n u.n).option.put _ = _
  rw [bijection_self]
  rfl

theorem value_dead (q : Packet) (h : ¬active q) :
    q.value = if equal q then (Codec.answer 0).put (some 1) else [false] := by
  by_cases e : equal q
  · rcases q with ⟨r,s,G,H,p,x,y⟩
    change r = s at e
    subst s
    have v : r = 0 := Nat.eq_zero_of_not_pos fun j => h ⟨rfl,j⟩
    subst r
    rfl
  · rw [value,witness,dite_eq_right e,ite_eq_right e]; rfl

/-- The cross call is absent on unequal orders and on the empty pair.
Both group calls are still made. No maximum is passed to the machine. -/
def across (a : Packet) :=
  if e : active a then Ask.batches L R S (free (unpack ⟨a,e⟩)) else 0

def batches (a : Packet) := max (across L R S a)
  (max (Side.batches L R S a.X) (Side.batches L R S a.Y))

theorem across_le (i : Subtype active) :
    Ask.batches L R S (free (unpack i)) ≤ batches L R S i.val := by
  apply le_max_of_le_left
  rw [across,dite_eq_left i.property]

variable (D : Schedule L)

def measured (a : Packet) := D.cost a.plan.t a.plan.b (batches L R S a)

theorem compare (h : SubsetProgram 20 R) : Routine c (measured L R S D) input value := by
  apply Routine.branch active active_bit
  · let f (i : Subtype active) := free (unpack i)
    have a := (Ask.solve (c := c) L R S D h).pull f
    have g := a.pre (x := fun i : Subtype active => i.val.input) send
    apply (g.raise (e := fun i : Subtype active => measured L R S D i.val)
      (fun i => D.raise _ _ (across_le L R S i))).congr
    intro i
    exact (value_live (unpack i)).symm.trans (congrArg value (unpack_diag i))
  · apply Routine.poly
    intro α Γ f w
    have e : Truth Γ (fun i => equal (f i).val) := equal_bit (fun i => (f i).val) w
    exact (e.word (Word.const _ ((Codec.answer 0).put (some 1))) (Word.bit _ false)).congr
      (fun i => (value_dead _ (f i).property).symm)

def result (a : Packet) := (GIE.reply a.r a.s).put a.output

theorem run_with (h : SubsetProgram 20 R) :
    Routine c (measured L R S D) input result := by
  have g := Side.group (c := c+2) L R S D h
  have x := (g.pull X).pre (x := input) (fun _ w => (readPair w).1)
  have y := (g.pull Y).pre (x := input) (fun _ w => (readPair w).2)
  have u := x.raise (e := measured L R S D)
    (fun _ => D.raise _ _ (le_max_of_le_right (le_max_left ..)))
  have v := y.raise (e := measured L R S D)
    (fun _ => D.raise _ _ (le_max_of_le_right (le_max_right ..)))
  exact (compare (c := c+1) L R S D h).concat (u.concat v)

include S in
theorem run (h : SubsetProgram 20 R) : Routine c (cost L) input result :=
  run_with L R S (Schedule.flat L) h

end Packet

end GIE.Groups
