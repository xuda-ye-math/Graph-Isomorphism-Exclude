module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Specified
public import GIReduce.Auxiliary.Projection.Kernel
public import GIMachine.Quartic.Affine.Operators.Flat

@[expose] public section

/-!
# Cutting out the preserving coefficients

For every basis element record the residuals of all images of the
supplied spanning rows. Kernel elimination retains exactly the
ordered coefficient rows used in a projection record.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open First.Image GI.Auxiliary.Projection

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m : α → ℕ} {C : ∀ i, Subalgebra (ZMod (p i)) (RowEnd (ZMod (p i)) (V i))}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}

private theorem residual_eq {p n : ℕ} [Fact p.Prime] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {C : Subalgebra (ZMod p) (RowEnd (ZMod p) V)}
    (b : Basis (Fin n) (ZMod p) V) (l : List V) (u : C) :
    Coeff.vector (l ×ˢ (axes b).tests)
      (fun z => z.2 (reduceRows l (axes b).tests (u.val.unop z.1))) =
      Elimination.row (preservationTests b l C) u := by
  rw [Elimination.row,Elimination.values,preservationTests,List.map_map]
  rfl

namespace Correction

variable (h : Correction Γ b a)
    (l : ∀ i, List (V i)) (hl : Word Γ (fun i => matrix (b i) (l i)))
include h hl

theorem residual (u : ∀ i, C i) (hu : Word Γ (fun i => vector (a i) (u i))) :
    Word Γ (fun i => Elimination.row (preservationTests (b i) (l i) (C i)) (u i)) := by
  let k := fun i => (l i).length
  let cs := fun i => (axes (b i)).tests
  let y := fun i v => (u i).val.unop v
  let z := fun i v => reduceRows (l i) (cs i) (y i v)
  have c := h.liftFin k
  have x := c.space.get (hl.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have hy := c.eval (fun w => u w.1) (hu.liftFin k) (fun w => (l w.1).get w.2) x
  have hz := Elimination.reduceRows (Γ := Γ.bindFin k) (V := fun w => V w.1)
    (p := fun w => p w.1) (fun w => cs w.1) (fun w => l w.1)
    (fun w => y w.1 ((l w.1).get w.2)) c.space.prime c.space.width (hl.liftFin k) hy
  have t := Elimination.map_rows (p := p) (V := V) (l := l) (cs := cs) z
    (Elimination.count hl) hz
  have f : Word Γ (fun i => Coeff.matrix (l i) (cs i) fun v g => g (z i v)) :=
    t.congr fun i => by rw [Elimination.rows,List.map_map]; rfl
  exact (Operators.flatten l cs (fun i v g => g (z i v)) h.space.width f).congr
    fun i => residual_eq (b i) (l i) (u i)

theorem preserving :
    Word Γ (fun i => matrix (a i) (preservingRows (a i) (b i) (l i))) := by
  let cs := fun i => preservationTests (b i) (l i) (C i)
  let ds := fun i => (axes (a i)).tests
  have z := h.coeff.source
  have hc : Num Γ (fun i => (cs i).length) :=
    ((Elimination.count hl).mul h.space.size).congr fun i => (preservationTests_length ..).symm
  have ha := (z.liftFin m).entry Sigma.snd (Num.finIndex Γ m)
  have hf := (h.liftFin m).residual (fun w => l w.1) (hl.liftFin m) (fun w => a w.1 w.2) ha
  have ht := Standard.columns a z.size cs (fun _ => id) hf
  have he : Word Γ (fun i => Elimination.rows (cs i) (axes (a i)).gens) :=
    ht.congr fun i => congrArg (Elimination.rows (cs i)) (List.map_id _)
  exact Elimination.kernel_with cs ds (fun i => (axes (a i)).gens)
    z.prime hc z.width he z.basis

omit hl in
theorem map_values (xs : ∀ i, List (C i)) (hw : Word Γ (fun i => matrix (a i) (xs i))) :
    Word Γ (fun i => matrix (rowEndBasis (b i)) ((xs i).map (C i).val.toLinearMap)) := by
  let k := fun i => (xs i).length
  have e := h.liftFin k
  have x := e.coeff.source.get (hw.liftFin k) Sigma.snd (Num.finIndex Γ k)
  exact Elimination.map_rows (p := p) (V := fun i => RowEnd (ZMod (p i)) (V i)) (l := xs)
    (cs := fun i => (axes (rowEndBasis (b i))).tests) (fun i => (C i).val.toLinearMap)
    (Elimination.count hw) (e.includeValue _ x)

theorem kernel :
    Word Γ (fun i => matrix (rowEndBasis (b i))
      ((preservingRows (a i) (b i) (l i)).map (C i).val.toLinearMap)) :=
  h.map_values _ (h.preserving l hl)

end Correction

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
