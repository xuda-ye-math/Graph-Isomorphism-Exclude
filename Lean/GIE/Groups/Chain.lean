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

def price (s : Side) := max (degree s.b) (L.price s.b)
def input (s : Side) := Codec.nat.put s.b ++ (Codec.nat.put s.n ++ board s.G.Adj)
def output (s : Side) := (Codec.permutation s.n).list.put s.generators

structure Given (Γ : Context α) (f : α → Side) : Prop where
  width : Num Γ (fun i => (f i).b)
  size : Num Γ (fun i => (f i).n)
  edge : Board Γ (fun i => (f i).G.Adj)

theorem read {f : α → Side} (w : Word Γ (fun i => (f i).input)) : Given Γ f := by
  obtain ⟨b,v⟩ := readNat w
  exact ⟨b,(readNat v).1,(readNat v).2⟩

theorem Given.write {f : α → Side} (h : Given Γ f) : Word Γ (fun i => (f i).input) :=
  h.width.put.append (h.size.put.append h.edge)

theorem count : Count input Side.n := fun f w => (read (f := f) w).size

def job (v : Machine.Cells Side.n Side.n) := v.1.1.prescribe v.1.2 v.2

theorem send :
    Transform (Machine.indexed (Machine.indexed input Side.n) (fun z => z.1.n))
      (fun v => (job v).input) := by
  intro α Γ f w
  obtain ⟨y,w⟩ := readNat w
  obtain ⟨x,w⟩ := readNat w
  have v := read (f := fun i => (f i).1.1) w
  have h : Search.Known Γ (fun i => (job (f i)).room) := ⟨v.width,v.size,v.edge,v.edge⟩
  exact writePair h.write (fix_board (x := fun i => (f i).1.2) (y := fun i => (f i).2) v.size x y)

include S in
theorem fill (hr : SubsetProgram 20 R) : Routine c (price L) input (fun s => matrix s.trials) := by
  apply Routine.grid (n := Side.n) (m := Side.n) (j := 0)
    (f := fun s i j => (s.prescribe i j).encoded) count count
  exact ((Ask.solve (c := 0) L R S hr).pull job).pre send

include S in
theorem group (hr : SubsetProgram 20 R) : Routine c (price L) input output := by
  refine ((fill (c := c+1) L R S hr).call (z := input) input
    (fun _ w => w) (fun _ w => w)).post ?_
  intro α Γ f w
  exact read_trials (s := fun i => (f i).trials) (count f (readPair w).1) (readPair w).2

end Side

end GIE.Groups
