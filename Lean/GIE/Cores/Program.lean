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

variable {l d : ℕ} (L : Port) (D : Schedule L) (S : Backend.Tables l) {R : CoprimeSolver}

def price (u : Compare) := Query.cost L D u.query

def input (u : Compare) := pair u.toRequest.input (pair u.T.word
  (pair (Arrays.code fun x => Codec.nat.put (u.left.name x).val)
    (Arrays.code fun x => Codec.nat.put (u.right.name x).val)))

theorem pack {f : α → Compare}
    (v : Selection.Request.Known Γ (fun i => (f i).toRequest)) (a : Index.Visible Γ (fun i => (f i).T))
    (p : Cut.Known.Names Γ (fun i => (f i).left))
    (q : Cut.Known.Names Γ (fun i => (f i).right)) :
    Word Γ (fun i => (f i).input) := writePair v.write (writePair a.write (writePair p q))

theorem load : Query.Load input query := by
  intro α Γ f w
  obtain ⟨v,r⟩ := readPair w
  have h := Selection.Request.read (f := fun i => (f i).toRequest) v
  obtain ⟨a,p⟩ := readPair r
  exact ⟨h.basic.degree,h.basic.width,
    route_known h.basic.left h.basic.width h.basic.degree h.length h.cap,
    route_known h.basic.right h.basic.width h.basic.degree h.length h.cap,
    (readPair p).1,(readPair p).2,Index.read a⟩

def count (u : Compare) := Request.trials u.toRequest

theorem length : Count input count := by
  intro α Γ f w
  have v := Selection.Request.read (f := fun i => (f i).toRequest) (readPair w).1
  exact (Truth.num v.length (.const _ 0)).number (v.basic.size.mul v.basic.size) v.cap

theorem routine (h : SubsetProgram 20 R) :
    Routine d (price L D) input (fun u => Candidate.record (u.answer L R S)) := by
  refine Query.routine (x := input) (u := query) (r := count) (d := d) (j := 0) L D S h load length (fun u => Request.pools u.toRequest R) ?_
  let f (z : Positions count) : Request.Jobs := ⟨z.1.toRequest,z.2⟩
  have r := (Request.routine (d := 0) h).pull f
  have v : Routine 0 (fun z : Positions count => Query.cost L D z.1.query)
      (Request.tape ∘ f) (fun z => Candidate.word (Request.pools (f z).1 R (f z).2)) :=
    r.raise (fun _ => le_max_left _ _)
  apply v.pre
  intro α Γ e w
  obtain ⟨j,a⟩ := readNat w
  exact j.put.append (readPair a).1

end Compare

end GIE.Cores
