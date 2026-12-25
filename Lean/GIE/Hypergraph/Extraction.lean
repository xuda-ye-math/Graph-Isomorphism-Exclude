module

public import GIE.Hypergraph.Input
public import GIE.Machine.Pair

@[expose] public section

/-! # Reading inverse witnesses and the unmodified self generators -/

noncomputable section
namespace GIE.Hypergraph

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted GI.RAM.First.Quartic.Inflation
open GIE.Machine GI.FiniteAlgebra.Transport

variable {S : CoprimeSolver} {k : ℕ}

def Same.first (S : CoprimeSolver) (q : Same) :=
  (Codec.permutation q.n).option.put (q.witness S)

def Same.rest (S : CoprimeSolver) (q : Same) :=
  (Codec.permutation q.n).list.put (Solvable.generators (q.result S))

def received (S : CoprimeSolver) (q : Same) := pair q.payload (q.written S)

theorem read_all {α : Type} {Γ : Context α} {q : α → Same}
    (w : Word Γ (fun i => received S (q i))) :
    Word Γ (fun i => (q i).first S) ∧ Word Γ (fun i => (q i).rest S) := by
  obtain ⟨s,y⟩ := readPair w
  have hn := readSize (q := q) s
  let p := fun i => MonoidHom.id (Perm (Fin (q i).n))
  let v := fun i => (q i).result S
  obtain ⟨a,b⟩ := Solvable.parts p v hn y
  have ht := Solvable.absent p v y
  constructor
  · apply (Word.iteEq ht (Num.const Γ 1) (Word.bit Γ false)
      ((Word.bit Γ true).append (b.inv hn))).congr
    intro i
    change (if bit (v i = none) = 1 then _ else _) =
      (Codec.permutation (q i).n).option.put ((v i).map (fun z => z.rep⁻¹))
    dsimp only
    cases v i with
    | none => rw [ite_eq_left (bit_true rfl)]; rfl
    | some z => rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none z))]; rfl
  · apply Word.congr a
    intro i
    simp [Same.rest,p,v]

theorem receive (h : Service (k+1) S) :
    Routine k (fun q => max 5 q.n) Same.payload (received S) :=
  Routine.call h Same.payload (fun _ h => h) (fun _ h => h)

theorem self_program (h : Service (k+1) S) :
    Routine k (fun x => max 5 x.n) Side.word
      (fun x => (Codec.permutation x.n).list.put (group S x)) := by
  have a : Routine k (fun q => max 5 q.n) Same.payload (Same.rest S) :=
    (receive h).post (fun e w => (read_all (S := S) (q := e) w).2)
  exact (a.pull Same.diagonal).pre fun _ w => writePair w w

theorem cross_program (h : Service (k+1) S) :
    Routine k (fun q => max 5 q.n) Same.payload (Same.first S) :=
  (receive h).post fun e w => (read_all (S := S) (q := e) w).1

end GIE.Hypergraph
