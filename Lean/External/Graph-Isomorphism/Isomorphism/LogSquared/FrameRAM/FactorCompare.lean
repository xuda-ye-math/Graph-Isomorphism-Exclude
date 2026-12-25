module

public import Isomorphism.LogSquared.FrameRAM.FactorTransport

@[expose] public section

/-! # Compare center isomorphisms using only the images of a prime basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

open GI.RAM.First.Quartic.LabelScheme

theorem sameFields {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K L : α → Type} [∀ i, Field (K i)] [∀ i, Field (L i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (L i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (L i)}
    (f g : ∀ i, K i ≃ₐ[ZMod (p i)] L i)
    (hf : Map Γ a b (fun i => (f i).toLinearMap))
    (hg : Map Γ a b (fun i => (g i).toLinearMap)) :
    Num Γ (fun i => bit (f i = g i)) := by
  let x := fun z : Σ i, Fin (n i) => a z.1 z.2
  have e := Inspect.equal (Γ := Γ.bindFin n) (fun z => axes (b z.1))
    (fun z => f z.1 (x z)) (fun z => g z.1 (x z))
    ((hf.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))
    ((hg.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))
  apply (bit_forall (q := fun i j => f i (a i j) = g i (a i j)) hf.source.size e).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro h
    have eq : (f i).toLinearMap = (g i).toLinearMap := (a i).ext h
    exact AlgEquiv.ext (fun v => DFunLike.congr_fun eq v)
  · intro h j
    rw [h]

end Splitting

end GI.LogSquared.FrameRAM
end
