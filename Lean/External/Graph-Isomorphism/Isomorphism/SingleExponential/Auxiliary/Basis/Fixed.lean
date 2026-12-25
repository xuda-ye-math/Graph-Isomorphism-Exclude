module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Window

@[expose] public section

/-!
# Right multipliers preserving a specified subspace

For each candidate basis multiplier, multiply every spanning row
and retain all residual tests. Intersect the resulting right
multipliers with the current algebra by elimination.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Common

namespace Motion

private theorem tests {p n : ℕ} [Fact p.Prime] {M : Type} [Ring M] [Algebra (ZMod p) M]
    (b : Basis (Fin n) (ZMod p) M) (l : List M) (u : M) :
    Coeff.vector (l ×ˢ (axes b).tests)
      (fun z => z.2 (reduceRows l (axes b).tests (z.1 * u))) =
      Elimination.row (preservationTests b l M) u := by
  rw [Elimination.row,Elimination.values,preservationTests,List.map_map]
  rfl

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (M i)}
    {C : ∀ i, Subalgebra (ZMod (p i)) (M i)}
    (h : Nonunit.Visible Γ b)
    (l : ∀ i, List (M i)) (hl : Word Γ (fun i => matrix (b i) (l i)))
include h hl

theorem residual (u : ∀ i, M i) (hu : Word Γ (fun i => vector (b i) (u i))) :
    Word Γ (fun i => Elimination.row (preservationTests (b i) (l i) (M i)) (u i)) := by
  let k := fun i => (l i).length
  let cs := fun i => (axes (b i)).tests
  let z := fun i v => reduceRows (l i) (cs i) (v * u i)
  have s : Shown Γ b := ⟨h.prime,h.size⟩
  have im := (h.liftFin k).mul (fun w => (l w.1).get w.2) (fun w => u w.1)
    (s.entries hl) (hu.liftFin k)
  have hz := Elimination.reduceRows (Γ := Γ.bindFin k) (V := fun w => M w.1)
    (p := fun w => p w.1) (fun w => cs w.1) (fun w => l w.1)
    (fun w => (l w.1).get w.2 * u w.1) (h.prime.liftFin k) (s.width.liftFin k)
    (hl.liftFin k) im
  have t := list_map (b := b) (l := l) (f := z) (Elimination.count hl) hz
  have f : Word Γ (fun i => Coeff.matrix (l i) (cs i) fun v g => g (z i v)) :=
    t.congr fun i => by rw [matrix,Elimination.rows,List.map_map]; rfl
  exact (Operators.flatten l cs (fun i v g => g (z i v)) s.width f).congr
    fun i => tests (b i) (l i) (u i)

theorem fixed : Word Γ (fun i => matrix (b i) (Window.fixed (b i) (l i)).list) := by
  let cs := fun i => preservationTests (b i) (l i) (M i)
  let ds := fun i => (axes (b i)).tests
  have s : Shown Γ b := ⟨h.prime,h.size⟩
  have hc : Num Γ (fun i => (cs i).length) :=
    ((Elimination.count hl).mul s.size).congr fun i => (preservationTests_length ..).symm
  have ha := (s.liftFin n).entry Sigma.snd (Num.finIndex Γ n)
  have hf := residual (h.liftFin n) (fun w => l w.1) (hl.liftFin n) (fun w => b w.1 w.2) ha
  have ht := Standard.columns b s.size cs (fun _ => id) hf
  have he : Word Γ (fun i => Elimination.rows (cs i) (axes (b i)).gens) :=
    ht.congr fun i => congrArg (Elimination.rows (cs i)) (List.map_id _)
  exact Elimination.kernel_with cs ds (fun i => (axes (b i)).gens) s.prime hc s.width he s.basis

theorem subalgebra (r : ∀ i, Rows (C i) (n i))
    (hr : Word Γ (fun i => matrix (b i) (r i).list)) :
    Word Γ (fun i => matrix (b i) (Window.subalgebra (b i) (r i) (l i)).list) :=
  (Map.identity (show Shown Γ b from ⟨h.prime,h.size⟩)).slice _ (fixed h l hl) _ hr

end Motion

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
