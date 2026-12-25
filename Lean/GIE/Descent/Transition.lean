module

public import GIE.Descent.Storage
public import GIE.Machine.Branch

@[expose] public section

/-! # Reading the termination test, preparing a certificate and advancing once -/

noncomputable section
namespace GIE.Descent

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
variable {X Y : ∀ i, List (Row (b i))} {l : ∀ i, List (Map (b i))}
  {f g : ∀ i, Map (b i)} {j : ∀ i, Slot (X i)} {s : ∀ i, Stamp (listGroup (l i))}

structure Turn where
  q : Task
  n : Node q

namespace Turn

variable {e : α → Turn}

def input (x : Turn) := pair x.q.input x.n.word

structure Given (Γ : Context α) (e : α → Turn) : Prop where
  task : Task.Given Γ (fun i => (e i).q)
  list : PermList Γ (fun i => (e i).n.gens)
  coset : Word Γ (fun i => Candidate.record (e i).n.fiber.answer)

theorem read (w : Word Γ (fun i => (e i).input)) : Given Γ e := by
  obtain ⟨a,b⟩ := readPair w
  obtain ⟨r,t⟩ := readPair b
  exact ⟨Task.read a,r,t⟩

theorem test : Condition input (fun t => t.n.done) := by
  intro α Γ e w
  have h := read (e := e) w
  exact (Candidate.absent (r := fun i => (e i).n.fiber.answer) h.coset).either
    (h.list.included h.task.target h.task.degree)

abbrev Open := {x : Turn // ¬x.n.done}

def gap (x : Open) := x.val.n.gap x.property

theorem read_gap : Transform (fun t : Open => t.val.input) (fun t => (gap t).input) := by
  intro α Γ e w
  have r := read (e := fun i => (e i).val) w
  exact r.task.degree.put.append (writePair r.task.target r.list)

variable (p : Provider) (S : CoprimeSolver)

def prepare (x : Open) := x.val.n.step p x.property

theorem assemble : Transform (fun t : Open => pair t.val.input (description (p.mark (gap t))))
    (fun t => (prepare p t).input) := by
  intro α Γ e w
  obtain ⟨u,v⟩ := readPair w
  have r := read (e := fun i => (e i).val) u
  refine Step.Given.write (q := fun i => prepare p (e i))
    ⟨r.task.degree,r.list,Shown.read v,r.task.left,r.task.right,Candidate.read r.task.degree ?_⟩
  exact r.coset.congr fun i => congrArg Candidate.record
    (Option.some_get ((e i).val.n.has (e i).property)).symm

theorem prepare_run {d : ℕ} :
    Routine d (fun t : Open => max 5 t.val.q.b) (fun t => t.val.input)
      (fun t => (prepare p t).input) :=
  (((p.run.pull gap).reserve (d+1)).call (fun t : Open => t.val.input)
    (fun _ h => h) read_gap).post (assemble p)

def service (S : CoprimeSolver) (d : ℕ) : Prop :=
  Routine d (fun q : Step => max 5 q.b) Step.input (fun q => q.value S)

theorem run {d : ℕ} (h : service S d) :
    Routine d (fun t : Turn => max 5 t.q.b) input (fun t => (t.n.advance p S).word) := by
  apply Routine.branch (fun t => t.n.done) test
  · apply Routine.poly
    intro α Γ e w
    apply Word.congr (readPair w).2
    intro i
    dsimp only
    rw [Node.advance,dite_eq_left (e i).property]
  · refine ((prepare_run p).trans (Routine.pull h (prepare p))).congr ?_
    intro x
    rw [Node.advance,dite_eq_right x.property]
    rfl

end Turn

end GIE.Descent
