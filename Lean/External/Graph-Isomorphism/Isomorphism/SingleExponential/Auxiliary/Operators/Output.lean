module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Choose

@[expose] public section

/-!
# Displaying the induced action

The inclusion of the computed space takes row coordinates in both
directions. Apply the inverse ambient automorphism to each included basis
row and read back the result. The identity has the same preimage for
every generator.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM Equiv
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.Escape

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {X G F A : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, G i →* Perm (X i)}
    {ρ : ∀ i, G i →* A i ≃ₐ[F i] A i} {l : ∀ i, List (G i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Input Γ d π ρ l b)
include h

open GI.Position.Batches (rowEndBasis)
open MulOpposite

variable {m : α → ℕ} (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (F i))
    (ha : Word Γ (fun i => matrix (b i) (scalarRows (a i) (A i))))
include ha

variable (z : ∀ i, A i) (hz : Word Γ (fun i => vector (b i) (z i)))
include hz

theorem one :
    Word Γ (fun i => vector (testBasis (a i) (b i) (ρ i) (z i) (l i) (h.top i)).2
      (identity (ρ i) (z i))) :=
  (h.embedding a ha z hz).back (fun _ => Subtype.val_injective) _ h.algebra.one

theorem inducedMatrix (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => ShortRAM.action (π i) (d i) (g i))) :
    Word Γ (fun i => vector (rowEndBasis (testBasis (a i) (b i) (ρ i) (z i) (l i) (h.top i)).2)
      (op (((induced (ρ i) (z i)).act (g i)).restrictScalars (ZMod (p i))))) := by
  let k := fun i => (testBasis (a i) (b i) (ρ i) (z i) (l i) (h.top i)).1
  have c := h.embedding a ha z hz
  have t := h.atLabel (fun i => (g i)⁻¹) (Word.congr (hg.inv h.degree) fun i => by simp only [map_inv])
  apply c.pack (fun _ => Subtype.val_injective)
  have x := (c.liftFin k).atBasis Sigma.snd (Num.finIndex Γ k)
  exact (t.liftFin k).apply _ x

theorem generators :
    Word Γ (fun i => matrix (rowEndBasis (testBasis (a i) (b i) (ρ i) (z i) (l i) (h.top i)).2)
      ((l i).map fun g => op (((induced (ρ i) (z i)).act g).restrictScalars (ZMod (p i))))) := by
  let u := fun i => ShortRAM.action (π i) (d i)
  let k := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => u i) h.perms
  have hg := Atom.Probe.entries (l := l) (f := fun i => u i) h.perms h.degree
  exact list_map (l := l)
    (b := fun i => rowEndBasis (testBasis (a i) (b i) (ρ i) (z i) (l i) (h.top i)).2)
    (f := fun i g => op (((induced (ρ i) (z i)).act g).restrictScalars (ZMod (p i)))) hn
    ((h.liftFin k).inducedMatrix (fun w => a w.1) (ha.liftFin k)
      (fun w => z w.1) (hz.liftFin k) (fun w => (l w.1).get w.2) hg)

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
