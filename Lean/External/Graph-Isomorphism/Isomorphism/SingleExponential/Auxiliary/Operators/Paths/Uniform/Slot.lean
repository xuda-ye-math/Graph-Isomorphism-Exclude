module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Uniform.Read

@[expose] public section

/-!
# The least failing pair of arrival indices
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem coordinates4 {v : α → ℕ} (hv : Num Γ v)
    (r : ∀ i, Fin ((v i * v i) * (v i * v i))) (hr : Num Γ (fun i => (r i).val)) :
    Num Γ (fun i => (r i).divNat.divNat.val) ∧ Num Γ (fun i => (r i).divNat.modNat.val) ∧
    Num Γ (fun i => (r i).modNat.divNat.val) ∧ Num Γ (fun i => (r i).modNat.modNat.val) := by
  have pairs := coordinates (m := fun i => v i * v i) r (hv.mul hv) hr
  have left := coordinates (m := v) (fun i => (r i).divNat) hv pairs.1
  have right := coordinates (m := v) (fun i => (r i).modNat) hv pairs.2
  exact ⟨left.1,left.2,right⟩

theorem slotBit (h : Given Γ a) (r : ∀ i, (a i).Quad)
    (hr : Num Γ (fun i => (r i).val)) :
    Num Γ (fun i => bit ((a i).test (r i))) := by
  obtain ⟨u,v,x,y⟩ := coordinates4 (vertexCountNum h) r hr
  apply (badBit h (fun i => (r i).divNat.divNat) (fun i => (r i).divNat.modNat)
    (fun i => (r i).modNat.divNat) (fun i => (r i).modNat.modNat) u v x y).congr
  intro i
  simp only [Task.test, BadQuadSlot, quadI, quadJ, quadK1, quadK2, Task.idx, qVNum, Task.N,
    qNet, Task.D, qGuide, Task.w]

theorem slotNum (h : Given Γ a) : Num Γ (fun i => (a i).slot.val) := by
  let n := fun i => (a i).V * (a i).V
  let m := fun i => n i * n i
  have v := vertexCountNum h
  have hm : Num Γ m := (v.mul v).mul (v.mul v)
  have ext : Given (Γ.bindFin m) (fun z => a z.1) :=
    h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  refine firstFin (Γ := Γ) (n := m) (p := fun i => (a i).test)
    hm (slotBit ext Sigma.snd (Num.finIndex Γ m)) (fun i => (a i).slot) ?_ ?_
  · intro i
    let b := a i
    exact firstBadQuadSlot_spec b.q.aBasis.2 b.q.bBasis.2 b.hf b.w b.q.gens b.same b.failed
  intro i
  let b := a i
  exact firstBadQuadSlot_min b.q.aBasis.2 b.q.bBasis.2 b.hf b.w b.q.gens b.same b.failed

theorem startShown (h : Given Γ a) : Shown Γ (a := a) (fun i => (a i).start) := by
  obtain ⟨u,v,x,y⟩ := coordinates4 (vertexCountNum h) (fun i => (a i).slot) (slotNum h)
  dsimp only [Task.start, firstBadOptionPair, BadQuad.toOptionPair, quadI, quadJ, quadK1, quadK2]
  exact ⟨u.congr (fun i => by rw [Task.idx, qVNum, Equiv.symm_apply_apply]),
    v.congr (fun i => by rw [Task.idx, qVNum, Equiv.symm_apply_apply]),
    x.congr (fun i => by rw [Task.idx, qVNum, Equiv.symm_apply_apply]),
    y.congr (fun i => by rw [Task.idx, qVNum, Equiv.symm_apply_apply])⟩

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM
