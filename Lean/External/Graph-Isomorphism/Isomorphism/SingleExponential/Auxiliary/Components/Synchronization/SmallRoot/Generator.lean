module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Generator
public import Isomorphism.SingleExponential.Auxiliary.Components.Endpoints
public import Isomorphism.SingleExponential.Auxiliary.Basis.Quotient
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring

@[expose] public section

/-!
# Ideal generators in the displayed algebra

Write the right multiplication map on the ideal in its own basis.
The identity has a preimage for every semisimple ambient algebra.
Sending it back to the ambient coordinates gives the diagonal entry.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open Formula First First.Image GI.Faithful GI.RAM.Quartic BasisRAM

namespace IdealRAM

variable {α : Type} {Γ : Formula.Context α} {p m : α → ℕ} [∀ i, Fact (p i).Prime]
    {C : α → Type} [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)} {I : ∀ i, Ideal (C i)}
    (h : Nonunit.Visible Γ b) (u : Subbasis Γ b (fun i => IdealRows.space (ZMod (p i)) (I i)))
include h u

open IdealRows in
theorem actionMap :
    BasisRAM.Map Γ (fun i => basis (b i) (I i)) (fun i => rowEndBasis (basis (b i) (I i)))
      (fun i => multiply (I i)) := by
  let n := fun i => (standardBasis (b i) (space (ZMod (p i)) (I i))).1
  let v := fun i => basis (b i) (I i)
  let r := fun z : Σ i, Fin (n i) => n z.1
  refine ⟨u.source,u.source.endBasis,u.source.collect _ (fun i => multiply (I i)) ?_⟩
  let T := fun z : Σ i, Fin (n i) => multiply (I z.1) (v z.1 z.2)
  have g := u.liftFin n
  apply g.source.pack T
  apply g.source.collect (fun z => v z.1) (fun z => (T z).unop)
  have d := g.liftFin r
  apply d.back (fun _ => Subtype.val_injective)
  exact ((h.liftFin n).liftFin r).mul _ _
    (d.atBasis Sigma.snd (Num.finIndex _ r))
    ((g.atBasis Sigma.snd (Num.finIndex _ n)).liftFin r)

theorem generator :
    Word Γ (fun i => vector (b i) (IdealRows.generator (b i) (I i))) := by
  have a := actionMap h u
  exact u.apply _ (a.preimage (fun _ => 1) u.source.endRing.one)

theorem conjugate (v : ∀ i, (C i)ˣ) (hv : Word Γ (fun i => vector (b i) (v i).val)) :
    Word Γ (fun i => vector (b i) (((v i)⁻¹).val * IdealRows.generator (b i) (I i) * (v i).val)) :=
  h.mul _ _ (h.mul _ _ (BasisRAM.inverse h v hv) (generator h u)) hv

end IdealRAM

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
