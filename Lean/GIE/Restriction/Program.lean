module

public import GIE.Restriction.Project
public import GIE.Integration.Expansion

@[expose] public section

/-! # Bit program for the projected answer, including both masks -/

noncomputable section
namespace GIE.Lift.Expansion

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Transport GIE.Boundary GIE.Closure

def reply (u : Expansion) (r : Candidate.Result u.size) :=
  pair (mask u.left) (pair (mask u.right) (Candidate.record r))

theorem project_word (S : CoprimeSolver) :
    Transform (fun u : Expansion => pair u.input (Candidate.word (u.output S)))
      (fun u => u.reply (u.projected S)) := by
  intro α Γ f w
  obtain ⟨a,b⟩ := readPair w
  have h := visible (u := f) a
  have l : Mask Γ (fun i => (f i).left) :=
    compute h.size h.degree h.left.color h.left.arc h.left.seed
  have r : Mask Γ (fun i => (f i).right) :=
    compute h.size h.degree h.right.color h.right.arc h.right.seed
  have c := Boundary.Image.word (f := fun i => (f i).projection S) h.size l.count l r b
  exact writePair l (writePair r
    (compact_word (a := fun i => ((f i).projection S).result) l.count c))

theorem project_service {S : CoprimeSolver} (h : SubsetProgram 20 S) :
    Routine 16 Expansion.t input (fun u => u.reply (u.projected S)) :=
  ((expansion_service h).call input (fun _ w => w) (fun _ w => w)).post (project_word S)

end GIE.Lift.Expansion
