module

public import GIE.Groups.Collect

@[expose] public section

/-! # Uniform recovery on one side, including order zero -/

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

theorem fix_board {x y : ∀ i, Fin (n i)} (h : Num Γ n)
    (a : Num Γ (fun i => (x i).val)) (d : Num Γ (fun i => (y i).val)) :
    Board Γ (fun i => fixes (x i) (y i)) := by
  apply pin_known (x := y) h _ a d
  apply Board.make h h
  exact (Truth.less (ix Γ n) ((a.liftFin _).liftFin _)).both
    (Truth.same (n := next (next n)) (x := Sigma.snd) (y := fun z => z.1.2)
      (iy Γ n) (ix Γ n))

namespace Side

def batches (s : Side) :=
  Labels.peak fun x => Labels.peak fun y => Ask.batches L R S (s.prescribe x y)

theorem side_le (s : Side) (x y : Fin s.n) :
    Ask.batches L R S (s.prescribe x y) ≤ batches L R S s := by
  let f (x y : Fin s.n) := Ask.batches L R S (s.prescribe x y)
  exact (below_peak (f x) y).trans (below_peak (fun i => Labels.peak (f i)) x)

variable (D : Schedule L)

def price (s : Side) := D.cost s.plan.t s.plan.b (batches L R S s)

def input (s : Side) := pair (s.plan.word s.n) (Codec.nat.put s.n ++ board s.G.Adj)
def output (s : Side) := (Codec.permutation s.n).list.put s.generators

structure Given (Γ : Context α) (f : α → Side) : Prop where
  plan : Settings.Known Γ (fun i => (f i).n) (fun i => (f i).plan)
  size : Num Γ (fun i => (f i).n)
  edge : Board Γ (fun i => (f i).G.Adj)

theorem read {f : α → Side} (w : Word Γ (fun i => (f i).input)) : Given Γ f := by
  obtain ⟨b,v⟩ := readPair w
  exact ⟨Settings.read b,(readNat v).1,(readNat v).2⟩

theorem Given.write {f : α → Side} (h : Given Γ f) : Word Γ (fun i => (f i).input) :=
  writePair h.plan.write (h.size.put.append h.edge)

theorem count : Count input Side.n := fun f w => (read (f := f) w).size

def job (v : Machine.Cells Side.n Side.n) := v.1.1.prescribe v.1.2 v.2

theorem send :
    Transform (Machine.indexed (Machine.indexed input Side.n) (fun z => z.1.n))
      (fun v => (job v).input) := by
  intro α Γ f w
  obtain ⟨y,w⟩ := readNat w
  obtain ⟨x,w⟩ := readNat w
  have v := read (f := fun i => (f i).1.1) w
  have h : Search.Known Γ (fun i => (job (f i)).room) := ⟨v.plan,v.size,v.edge,v.edge⟩
  exact writePair h.write (fix_board (x := fun i => (f i).1.2) (y := fun i => (f i).2) v.size x y)

theorem fill (hr : SubsetProgram 20 R) : Routine c (price L R S D) input (fun s => matrix s.trials) := by
  apply Routine.grid (n := Side.n) (m := Side.n) (j := 0)
    (f := fun s i j => (s.prescribe i j).encoded) count count
  exact (((Ask.solve (c := 0) L R S D hr).pull job).pre send).raise
    (fun v => D.raise _ _ (side_le L R S v.1.1 v.1.2 v.2))

theorem group (hr : SubsetProgram 20 R) : Routine c (price L R S D) input output := by
  refine ((fill (c := c+1) L R S D hr).call (z := input) input
    (fun _ w => w) (fun _ w => w)).post ?_
  intro α Γ f w
  exact read_trials (s := fun i => (f i).trials) (count f (readPair w).1) (readPair w).2

end Side

end GIE.Groups
