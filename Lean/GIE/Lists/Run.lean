module

public import GIE.Lists.Job
public import GIE.Machine.Arrays

@[expose] public section

/-! # Paying for all list comparisons before a joint table test -/

noncomputable section
namespace GIE.Lists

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

namespace Job

def input (u : Job) := pair u.q.input (Codec.nat.put u.m ++ (Codec.nat.put u.b ++
  pair u.table.word (pair (Arrays.code fun i => board (u.P i))
    (pair (Arrays.code fun i => board (u.Q i)) (pair (board u.X) (board u.Y))))))

structure Visible (Γ : Context α) (f : α → Job) : Prop where
  stage : Word Γ (fun i => (f i).q.input)
  count : Num Γ (fun i => (f i).m)
  width : Num Γ (fun i => (f i).b)
  table : Index.Visible Γ (fun i => (f i).table)
  first : View Γ (fun i j => board ((f i).P j))
  second : View Γ (fun i j => board ((f i).Q j))
  left : Board Γ (fun i => (f i).X)
  right : Board Γ (fun i => (f i).Y)

variable {f : α → Job}

theorem read (w : Word Γ (fun i => (f i).input)) : Visible Γ f := by
  obtain ⟨s,w⟩ := readPair w
  obtain ⟨m,w⟩ := readNat w
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨a,w⟩ := readPair w
  obtain ⟨p,w⟩ := readPair w
  obtain ⟨q,w⟩ := readPair w
  exact ⟨s,m,b,Index.read a,p,q,(readPair w).1,(readPair w).2⟩

theorem Visible.write (h : Visible Γ f) : Word Γ (fun i => (f i).input) :=
  writePair h.stage (h.count.put.append (h.width.put.append
    (writePair h.table.write (writePair h.first (writePair h.second (writePair h.left h.right))))))

def size (u : Job) := u.q.n

theorem count : Count input size :=
  fun _ w => (readNat (readPair w).1).1

variable (L : Port) {d : ℕ}

def result (u : Job) := grid fun i j => Candidate.record (u.allowed L i j)

theorem answer : Routine d (fun u => L.price u.b) input (result L) := by
  refine Routine.grid (j := 0) (n := size) (m := size) (x := input) (d := fun u => L.price u.b)
     (f := fun u : Job => fun i j => Candidate.record (u.allowed L i j)) count count ?_
  refine (L.run.pull (fun z : Machine.Cells size size => z.1.1.task z.1.2 z.2)).pre ?_
  intro α Γ e w
  obtain ⟨j,w⟩ := readNat w
  obtain ⟨i,w⟩ := readNat w
  have h := read (f := fun i => (e i).1.1) w
  exact h.width.put.append (writePair
    (h.table.batch_word h.count h.width (A := fun a => (e a).1.1.X (e a).1.2)
      (Grid.row h.left (x := fun a => (e a).1.2) i))
    (h.table.batch_word h.count h.width (A := fun a => (e a).1.1.Y (e a).2)
      (Grid.row h.right (x := fun a => (e a).2) j)))

theorem trials : Routine d (fun u => L.price u.b) input (fun u => (u.trial L).input) := by
  refine ((answer (d := d+1) L).call input (Transform.refl _) (Transform.refl _)).post ?_
  intro α Γ e w
  obtain ⟨w,z⟩ := readPair w
  have h := read (f := e) w
  exact writePair h.stage (Pasting.Given.write (c := fun i => (e i).build L)
    ⟨h.width,h.first,h.second,z⟩)

def price (u : Job) := max u.q.t (L.price u.b)

theorem routine {l : ℕ} (S : Backend.Tables l) {R : CoprimeSolver} (h : SubsetProgram 20 R) :
    Routine d (price L) input (fun u => Candidate.record ((u.trial L).run R S)) := by
  refine Routine.trans ((trials L).raise (fun _ => le_max_right _ _)) ?_
  exact ((Pasting.Trial.routine S h).pull (fun u : Job => u.trial L)).raise
    (fun _ => le_max_left _ _)

end Job

end GIE.Lists
