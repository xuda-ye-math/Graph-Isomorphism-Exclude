module

public import Isomorphism.LogSquared.FrameRAM.StackPack

@[expose] public section

/-! # Right coefficient action copies one column into its prescribed position -/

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
variable {K : Type} [Field K] {n r : ℕ}

abbrev byUnit (x : Space K n r) (i : Fin (r*r)) :=
  Stack.pre (V := Fin n → K) (R := Fin r → K) (F := K)
    (MulOpposite.op (Stack.matrices K r i)) x

theorem unitAt (x : Space K n r) (i : Fin (r*r)) (j : Fin r) (l : Fin n) :
    entry (byUnit x i) j l =
      if (finProdFinEquiv.symm i).2 = j then entry x (finProdFinEquiv.symm i).1 l else 0 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h := Basis.end_apply_apply (Pi.basisFun K (Fin r)) (a,b) j
  simp only [Pi.basisFun_apply] at h
  have t : Stack.matrices K r (finProdFinEquiv (a,b)) (Pi.single j 1) =
      if b = j then Pi.single a 1 else 0 := by
    simpa only [Stack.matrices,Basis.reindex_apply,Equiv.symm_apply_apply] using h
  rw [Equiv.symm_apply_apply]
  change x (Stack.matrices K r _ (Pi.single j 1)) l = _
  rw [t]
  split <;> simp [entry]

end Stacks

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks
variable {p e n r : α → ℕ} [∀ i, Fact (p i).Prime] {K : α → Type}
    [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (ZMod (p i)) (Space (K i) (n i) (r i))]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (Space (K i) (n i) (r i))]
    {b : ∀ i, Basis (Fin (e i)) (ZMod (p i)) (K i)}
    (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hr : Num Γ r)

include h hn hr in
theorem applyUnit (x : ∀ i, Space (K i) (n i) (r i)) (hx : Word Γ (fun i => put (b i) (x i)))
    (t : ∀ i, Fin (r i*r i)) (ht : Num Γ (fun i => (t i).val)) :
    Word Γ (fun i => put (b i) (byUnit (x i) (t i))) := by
  obtain ⟨ha,hb⟩ := TowerReduction.splitIndex (n := r) hr t ht
  apply pack h hn hr
  intro β Δ u inc j l hj hl
  have v := get (h.weaken inc) (hn.weaken inc) (fun i => x (u i)) (hx.weaken inc)
    (fun i => (finProdFinEquiv.symm (t (u i))).1) l (ha.weaken inc) hl
  apply (Word.iteEq (hb.weaken inc) hj v (h.zero.weaken inc)).congr
  intro i
  simp only [unitAt,Fin.val_inj]
  split <;> rfl

end Stacks

end GI.LogSquared.FrameRAM
end
