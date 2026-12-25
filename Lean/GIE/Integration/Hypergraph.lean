module

public import GIE.Integration.Records
public import GIE.Hypergraph.Price
public import GIE.Hypergraph.Incidence

@[expose] public section

/-! # Repeated-edge hypergraph isomorphism with both full automorphism groups -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

namespace Hypergraph

def BoundOn (w : Instance → Bits) (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ n m r s : ℕ, r ≤ n → s ≤ n → ∀ (X : Edges r) (Y : Edges s),
    X.length ≤ m → Y.length ≤ m → ∃ z : FullReply r s, Correct X Y z ∧
      RAM.RunsIn p (w (⟨r,X⟩,⟨s,Y⟩)) ((reply r s).put z) (price a b n m)

/-- The list encoding writes the members of each edge in increasing order. -/
def Bound := BoundOn input

/-- The matrix encoding writes one incidence bit per vertex per occurrence. -/
def MatrixBound := BoundOn incidence

theorem export_program {k : ℕ} {S : CoprimeSolver} (h : Service (k+3) S)
    {w : Instance → Bits} (parse : RAM.First.Labels.Transform w input)
    (size : Paid occurrences parameter (fun q => (w q).length)) :
    ∃ (p : RAM.Program) (a b : ℕ), BoundOn w p a b := by
  obtain ⟨p,a,b,run⟩ := standalone (N := fun q : Instance => (w q).length)
    (d := parameter) (x := w) (y := output S) (k := k)
    ((program h).pre parse) (fun _ => le_rfl)
  obtain ⟨c,e,fee⟩ := size.change_size a b
  refine ⟨p,c*3^2+e,e,?_⟩
  intro n m r s hr hs X Y hx hy
  let q : Instance := (⟨r,X⟩,⟨s,Y⟩)
  refine ⟨answer S q,correct S q,(run q).mono ((fee q).trans ?_)⟩
  have v : parameter q ≤ max 5 n := max_le_max le_rfl (max_le hr hs)
  have t : occurrences q ≤ m := max_le hx hy
  exact (LogSquaredBudget.mono t v).trans (convert c e n m)

end Hypergraph

theorem hypergraph_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), Hypergraph.Bound p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  exact Hypergraph.export_program (S := S) (k := 17)
    (Hypergraph.service (Records.Rows.routine h)) (RAM.First.Labels.Transform.refl _) Hypergraph.paid

theorem incidence_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), Hypergraph.MatrixBound p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  exact Hypergraph.export_program (S := S) (k := 17)
    (Hypergraph.service (Records.Rows.routine h)) Hypergraph.readIncidence Hypergraph.incidence_paid

end GIE
