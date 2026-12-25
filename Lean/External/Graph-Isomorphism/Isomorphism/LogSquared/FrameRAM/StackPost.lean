module

public import Isomorphism.LogSquared.FrameRAM.StackTransform
public import Isomorphism.LogSquared.FrameRAM.StackUnit

@[expose] public section

/-! # Postcomposition on a stack from the entries of the normalized local action -/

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

abbrev post (r : ℕ) (f : (Fin n → K) ≃ₗ[K] (Fin n → K)) : Space K n r ≃ₗ[K] Space K n r :=
  f.congrRight

theorem postEntry (f : (Fin n → K) ≃ₗ[K] (Fin n → K)) (t : Fin (r*n)) (j : Fin r) (l : Fin n) :
    entry (post r f (basis K n r t)) j l = if (finProdFinEquiv.symm t).1 = j then
      f (Pi.single (finProdFinEquiv.symm t).2 1) l else 0 := by
  change f (basis K n r t (Pi.single j 1)) l = _
  rw [column]
  split <;> simp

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

def MatrixRead (Γ : Formula.Context α)
    (b : ∀ i, Basis (Fin (e i)) (ZMod (p i)) (K i))
    (f : ∀ i, (Fin (n i) → K i) ≃ₗ[K i] (Fin (n i) → K i)) :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ (j l : ∀ i, Fin (n (u i))), Num Δ (fun i => (j i).val) → Num Δ (fun i => (l i).val) →
    Word Δ (fun i => vector (b (u i)) (f (u i) (Pi.single (j i) 1) (l i)))

include h hn hr in
theorem move (f : ∀ i, (Fin (n i) → K i) ≃ₗ[K i] (Fin (n i) → K i)) (read : MatrixRead Γ b f)
    (x : ∀ i, Space (K i) (n i) (r i)) (hx : Word Γ (fun i => put (b i) (x i))) :
    Word Γ (fun i => put (b i) (post (r i) (f i) (x i))) := by
  refine (transform h (hr.mul hn) (fun i => basis (K i) (n i) (r i))
    (fun i => (post (r i) (f i)).toLinearMap) ?_).apply x hx
  intro β Δ u inc t ht
  obtain ⟨ha,hb⟩ := TowerReduction.splitIndex (n := fun i => r (u i)) (hn.weaken inc) t ht
  apply pack (h.weaken inc) (hn.weaken inc) (hr.weaken inc)
    (fun i => post (r (u i)) (f (u i)) (basis (K (u i)) (n (u i)) (r (u i)) (t i)))
  intro γ Ω v sub j l hj hl
  have w := read (Δ := Ω) (u := u ∘ v) ⟨sub.port ∘ inc.port,fun k z =>
    (sub.value (inc.port k) z).trans (inc.value k (v z))⟩
    (fun i => (finProdFinEquiv.symm (t (v i))).2) l (hb.weaken sub) hl
  apply (Word.iteEq (ha.weaken sub) hj w ((h.zero.weaken inc).weaken sub)).congr
  intro i
  simp only [postEntry,Fin.val_inj]
  split <;> rfl

end Stacks

end GI.LogSquared.FrameRAM
end
