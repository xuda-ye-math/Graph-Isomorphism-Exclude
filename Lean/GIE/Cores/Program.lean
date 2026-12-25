module

public import GIE.Cores.Compare

@[expose] public section

/-! # One program with either boundary port and a uniform exponent -/

noncomputable section
namespace GIE.Cores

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
open GIE.Pieces

variable {A B : ∀ i, Piece (n i)}

open GIE.Lists

namespace Compare

variable {l d : ℕ} (L : Port) (S : Backend.Tables l) {R : CoprimeSolver}

def price (u : Compare) := max u.t (L.price u.b)

def input (u : Compare) := pair u.toTest.input (pair u.T.word
  (pair (Arrays.code fun x => Codec.nat.put (u.left.name x).val)
    (Arrays.code fun x => Codec.nat.put (u.right.name x).val)))

theorem pack {f : α → Compare}
    (v : Test.Known Γ (fun i => (f i).toTest)) (a : Index.Visible Γ (fun i => (f i).T))
    (p : Cut.Known.Names Γ (fun i => (f i).left))
    (q : Cut.Known.Names Γ (fun i => (f i).right)) :
    Word Γ (fun i => (f i).input) := writePair v.write (writePair a.write (writePair p q))

theorem load : Query.Load input query := by
  intro α Γ f w
  obtain ⟨v,r⟩ := readPair w
  have h := Test.read (f := fun i => (f i).toTest) v
  obtain ⟨a,p⟩ := readPair r
  exact ⟨h.degree,h.width,core_known h.left h.width h.degree,core_known h.right h.width h.degree,
    (readPair p).1,(readPair p).2,Index.read a⟩

def count (u : Compare) := u.toTest.width

theorem length : Count input count := by
  intro α Γ f w
  have v := Test.read (f := fun i => (f i).toTest) (readPair w).1
  exact v.size.mul v.size

theorem routine (h : SubsetProgram 20 R) :
    Routine d (price L) input (fun u => Candidate.record (u.answer L R S)) := by
  refine Query.routine (x := input) (u := query) (r := count) (d := d) (j := 0) L S h load length (fun u => u.pools R) ?_
  let f (z : Positions count) : Test.Tests := ⟨z.1.toTest,z.2⟩
  have r := (Test.routine (d := 0) h).pull f
  have v : Routine 0 (fun z : Positions count => Query.cost L z.1.query)
      (Test.tape ∘ f) (fun z => Candidate.word ((f z).1.pools R (f z).2)) :=
    r.raise (fun _ => le_max_left _ _)
  apply v.pre
  intro α Γ e w
  obtain ⟨j,a⟩ := readNat w
  exact j.put.append (readPair a).1

end Compare

end GIE.Cores
