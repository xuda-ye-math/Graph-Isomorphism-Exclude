module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Diagonal
public import GIReduce.Auxiliary.Residue.Lift

@[expose] public section

/-!
# Recovering an admissible pair at a prescribed label

The slope uses the inverse of the second lift times the target,
with the inverse taken after multiplication. The two corrections
are multiplied on the left of their respective input lifts.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Residue

namespace Graph

variable {α : Type} {Γ : Formula.Context α} {p n m l t : α → ℕ} [∀ i, Fact (p i).Prime]
    {M W G H : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Group (G i)] [∀ i, Group (H i)]
    {E : ∀ i, Family (ZMod (p i)) (G i) (M i)}
    {B : ∀ i, Family (ZMod (p i)) (H i) (M i)}
    {π : ∀ i, M i →ₐ[ZMod (p i)] W i}
    {c : ∀ i, Basis (Fin (t i)) (ZMod (p i)) (M i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W i)}
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (E i).coeff}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i).coeff}
    (h : Nonunit.Visible Γ c) (hw : Nonunit.Visible Γ w)
    (hh : Map Γ c w (fun i => (π i).toLinearMap))
    (ha : Map Γ a c (fun i => (E i).coeff.val.toLinearMap))
    (hb : Map Γ b c (fun i => (B i).coeff.val.toLinearMap))
    (u : ∀ i, (M i)ˣ) (x : ∀ i, G i × H i)
    (hu : Word Γ (fun i => vector (c i) (u i).val))
    (hx : Word Γ (fun i => vector (c i) ((E i).lift (x i).1).val))
    (hy : Word Γ (fun i => vector (c i) ((B i).lift (x i).2).val))
include h hh hu hx hy

theorem slope : Word Γ (fun i => vector (w i) ((E i).slope (B i) (u i) (π i) (x i))) := by
  have hi := inverse h (fun i => (B i).lift (x i).2 * u i) (h.mul _ _ hy hu)
  exact hh.apply _ (h.mul _ _ hx hi)

include hw ha hb

theorem choices : Word Γ (fun i => unitCode (Diagonal.productBasis (a i) (b i))
    (Diagonal.choose ((π i).comp (E i).coeff.val) ((π i).comp (B i).coeff.val)
      (Double.Base.prime (p i)) (w i) (a i) (b i) ((E i).slope (B i) (u i) (π i) (x i)))) := by
  have A := restricted h (fun i => (E i).coeff.val) (fun _ => Subtype.val_injective) ha
  have C := restricted h (fun i => (B i).coeff.val) (fun _ => Subtype.val_injective) hb
  exact solve (f := fun i => (π i).comp (E i).coeff.val)
    (g := fun i => (π i).comp (B i).coeff.val) hw A C (ha.thenMap hh) (hb.thenMap hh)
    (slope h hh u x hu hx hy)

theorem correct (v : ∀ i, (M i)ˣ × (M i)ˣ)
    (he : ∀ i, (E i).solve (B i) (u i) (π i) (x i) (Double.Base.prime (p i))
      (w i) (a i) (b i) = some (v i)) :
    Word Γ (fun i => vector (c i) (v i).1.val) ∧
      Word Γ (fun i => vector (c i) (v i).2.val) := by
  have e := fun i => Option.map_eq_some_iff.mp (he i)
  choose z hz eq using e
  have t := value (choices h hw hh ha hb u x hu hx hy) z hz
  obtain ⟨hx',hy'⟩ := parts ha.source t
  have r := h.mul _ _ (ha.apply _ hx') hx
  have s := h.mul _ _ (hb.apply _ hy') hy
  exact ⟨r.congr fun i => by rw [← eq]; rfl,s.congr fun i => by rw [← eq]; rfl⟩

end Graph

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
