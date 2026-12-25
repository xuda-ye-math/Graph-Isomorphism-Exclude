module

public import Isomorphism.LogSquared.FrameRAM.StackPack

@[expose] public section

/-! # Turn readable field-linear basis images into a prime-linear evaluation algorithm -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

variable {p e n : α → ℕ} [∀ i, Fact (p i).Prime] {K V : α → Type}
    [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (e i)) (ZMod (p i)) (K i)}
    (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (a : ∀ i, Basis (Fin (n i)) (K i) (V i)) (f : ∀ i, V i →ₗ[K i] V i)
include h hn

theorem transform (read : ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ j : ∀ i, Fin (n (u i)), Num Δ (fun i => (j i).val) →
    Word Δ (fun i => vector (ExtensionRows.tower (b (u i)) (a (u i))) (f (u i) (a (u i) (j i))))) :
    BasisRAM.Map Γ (fun i => ExtensionRows.tower (b i) (a i))
      (fun i => ExtensionRows.tower (b i) (a i)) (fun i => (f i).restrictScalars (ZMod (p i))) := by
  let m := fun i => n i * e i
  have s : Shown Γ (fun i => ExtensionRows.tower (b i) (a i)) := ⟨h.prime,hn.mul h.size⟩
  refine ⟨s,s,s.collect _ _ ?_⟩
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨hj,hl⟩ := TowerReduction.splitIndex (n := fun z : Σ i, Fin (m i) => n z.1)
    (h.size.liftFin m) Sigma.snd (Num.finIndex Γ m)
  let j := fun z : Σ i, Fin (m i) => (finProdFinEquiv.symm z.2).1
  let l := fun z : Σ i, Fin (m i) => (finProdFinEquiv.symm z.2).2
  have w := read inc j hj
  have d : Shown Γ b := ⟨h.prime,h.size⟩
  apply (TowerReduction.smul (fun z => a z.1) (h.liftFin m) (hn.liftFin m)
    (fun z => b z.1 (l z)) (fun z => f z.1 (a z.1 (j z))) ((d.liftFin m).entry l hl) w).congr
  intro z
  apply congrArg (vector (ExtensionRows.tower (b z.1) (a z.1)))
  rw [← map_smul,← ExtensionRows.tower_apply]
  simp only [j,l,Prod.mk.eta,Equiv.apply_symm_apply]
  rfl

end Stacks

end GI.LogSquared.FrameRAM
end
