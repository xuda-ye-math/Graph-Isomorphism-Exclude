module

public import GIE.Descent.Batch
public import GIE.Machine.Unique

@[expose] public section

/-! # The simultaneous test charges every batch and returns the original action -/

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

open scoped Classical

theorem batch_read (hb : Num Γ b) (h : ReadList Γ X) (a : PermList Γ l) :
    ReadList Γ (fun i => batch (listGroup (l i)) (X i)) := by
  apply h.filter (fun i => eligible (listGroup (l i)))
  let n i := (X i).length
  have r := read_list h
  have e : Truth (Γ.bindFin n) (fun z => ((X z.1).get z.2).weight = 0) :=
    equal_bits (y := fun _ => 0) r.weight (.const _ (Binary.code 0))
  have v := r.generators.included (a.liftFin n) (hb.liftFin n)
  have u := (a.liftFin n).included r.generators (hb.liftFin n)
  exact (e.neg.both (Truth.both v u)).iff (fun _ =>
    and_congr (by omega) le_antisymm_iff.symm)

theorem number : Count Instance.input batches := by
  intro α Γ e w
  obtain ⟨_,a,b⟩ := read_input (z := e) w
  exact (a.append b).count

theorem subtask_input : Transform (Machine.indexed Instance.input batches)
    (fun z => (subtask z.1 z.2).input) := by
  intro α Γ e w
  obtain ⟨j,t⟩ := readNat w
  obtain ⟨n,x,y⟩ := read_input (z := fun i => (e i).1) t
  have a := read_row (r := fun i => ((e i).1.left ++ (e i).1.right).get (e i).2)
    ((x.append y).get (i := fun i => (e i).2) j)
  exact Task.Given.write (q := fun i => subtask (e i).1 (e i).2)
    ⟨n,a.generators,batch_read n x a.generators,batch_read n y a.generators⟩

theorem symmetric_read (hb : Num Γ b) : Present Γ (fun i => Hypergraph.symmetric (b i)) :=
  ⟨((hb.sub (.const Γ 5)).add (.const Γ 5)).congr (fun _ => by omega),hb,
    Word.congr (Affine.ShortDomain.swaps hb) fun i => by simp [Hypergraph.symmetric]⟩

variable (p : Provider) (S : CoprimeSolver) (T : Backend.Tables 38)

def pieces (q : Instance) (j : Fin (batches q)) : Candidate.Result q.b :=
  ((subtask q j).result p S).answer

theorem correct (q : Instance) :
    (Cells.diagonal (pieces p S q)).solutions = {g | Labels.Matches q.left q.right g} := by
  rw [Cells.diagonal_exact,← intersection]
  apply Set.ext
  intro g
  exact forall_congr' fun i =>
    Set.ext_iff.mp ((subtask q i).result p S).exact g

def solve (q : Instance) : Fiber {g | Labels.Matches q.left q.right g} (q.b*q.b) :=
  (T.meet (Hypergraph.symmetric q.b) (pieces p S q)).ofEq (correct p S q)

theorem execute (h : SubsetProgram 20 S) :
    Routine 0 (fun q : Instance => max 5 q.b) Instance.input
      (fun q => Candidate.record (solve p S T q).answer) := by
  refine T.simultaneous (k := 0) (fun q : Instance => Hypergraph.symmetric q.b)
    (pieces p S) (by decide) number ?_ ?_
  · exact fun e w => symmetric_read (read_input (z := e) w).1
  · exact ((Task.run p S h).pull (fun z : Positions batches => subtask z.1 z.2)).pre subtask_input

def port (h : SubsetProgram 20 S) : Port where
  price := max 5
  answer q := (solve p S T q).answer
  exact q := (solve p S T q).exact
  short q := (solve p S T q).short
  run := execute p S T h

end GIE.Descent
