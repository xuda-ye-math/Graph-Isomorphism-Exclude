module

public import Isomorphism.SingleExponential.Auxiliary.Site.Scalar

@[expose] public section

/-!
# Finding the first nonscalar factor

Scan the factor domains in the order given by normalization.
An empty scan result certifies that the whole action is scalar.
Otherwise the index is used in both nested cuts.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

open Classical

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {k : α → ℕ} {d : ∀ i, Forest.Display (w i).x (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

namespace Visible

variable (h : Visible Γ w) (a : DomainWire.Listed Γ d)
include h a

theorem activity :
    Num (Γ.bindFin k) (fun z => bit (¬ (d z.1).parts.block {z.2} ≤
      scalars (w z.1).localPair.D.action)) :=
  bit_not ((h.liftFin k).all_scalar
    (one_domain (d := fun z : Σ i, Fin (k i) => d z.1)
      (Archive.Visible.liftFin a k) Sigma.snd (Num.finIndex Γ k)))

theorem inactive :
    Num Γ (fun i => bit (Model.active (w i).localPair (d i).parts = none)) := by
  apply (noneFin (p := fun i j => ¬ (d i).parts.block {j} ≤
    scalars (w i).localPair.D.action) (DomainWire.Listed.count a) (h.activity a)).congr
  intro i
  simp only [Model.active,List.find?_eq_none,List.mem_finRange,forall_const,decide_eq_true_eq]

theorem active (j : ∀ i, Fin (k i))
    (e : ∀ i, Model.active (w i).localPair (d i).parts = some (j i)) :
    Num Γ (fun i => (j i).val) := by
  apply firstFin (p := fun i l => ¬ (d i).parts.block {l} ≤
    scalars (w i).localPair.D.action) (DomainWire.Listed.count a) (h.activity a) j
  · exact fun i => Model.nonscalar _ _ (e i)
  intro i t lt
  obtain ⟨l,hl,_,miss⟩ := firstIndex (xs := List.finRange (k i)) (e i)
  have eq : l.val = (j i).val := by
    rw [List.get_eq_getElem,List.getElem_finRange] at hl
    exact congrArg Fin.val hl
  have f := miss (t.cast List.length_finRange.symm) (lt.trans_eq eq.symm)
  dsimp only at f
  rw [List.get_eq_getElem,List.getElem_finRange] at f
  exact fun ht => f (decide_eq_true ht)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
