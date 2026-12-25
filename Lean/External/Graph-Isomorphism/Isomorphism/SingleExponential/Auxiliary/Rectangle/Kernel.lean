module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Operators
public import GIMachine.Quartic.Affine.Nonunit.Commutator
public import GIMachine.Quartic.Affine.Nonunit.Find

@[expose] public section

/-!
# Visible linear equations for a centralizing lift

Translate the coefficient rows by the given lift. Compute commutators
in the ambient multiplication table and retain the first nonzero row
of the simultaneous kernel, in the order chosen by elimination.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Equations

private theorem nonzero {α : Type} {Γ : Formula.Context α} {p n : α → ℕ}
    [∀ i, Fact (p i).Prime] {V : α → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    (s : Shown Γ b) (l : ∀ i, List (V i)) (hl : Word Γ (fun i => matrix (b i) (l i)))
    (q : ∀ i, V i → Bool) (hq : ∀ i x, q i x = true ↔ x ≠ 0) :
    Word Γ (fun i => Elimination.result (axes (b i)).tests ((l i).find? (q i))) := by
  let k := fun i => (l i).length
  have hx := (s.liftFin k).get (hl.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have ht := Nonunit.is_zero (α := Σ i, Fin (k i)) (Γ := Γ.bindFin k)
    (p := fun w => p w.1) (V := fun w => V w.1)
    (fun w => axes (b w.1)) (fun w => (l w.1).get w.2) hx
  refine Nonunit.findRow (p := p) (V := V) (cs := fun i => (axes (b i)).tests)
    l q s.width hl ?_
  exact (bit_not ht).congr fun w => congrArg bit
    (propext (hq w.1 ((l w.1).get w.2)).symm)


variable {α : Type} {Γ : Formula.Context α}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {G : α → Type} [∀ i, Group (G i)]
    (E : ∀ i, Family (ZMod (p i)) (G i) (M i))
    (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (E i).coeff)
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (M i))
    (h : Nonunit.Visible Γ b)
    (d : Map Γ a b (fun i => (E i).coeff.val.toLinearMap))
    (g : ∀ i, G i) (hg : Word Γ (fun i => vector (b i) ((E i).lift (g i)).val))

include h d hg

theorem translatedRows :
    Word Γ (fun i => matrix (b i) (Rectangle.translated (E i) (a i) (g i))) := by
  let T := fun i =>
    (LinearMap.mulRight (ZMod (p i)) ((E i).lift (g i)).val).comp (E i).coeff.val.toLinearMap
  apply d.source.collect b (fun i => T i)
  exact (h.liftFin m).mul (fun z => (a z.1 z.2).val) (fun z => ((E z.1).lift (g z.1)).val)
    ((d.liftFin m).atBasis Sigma.snd (Num.finIndex Γ m)) (hg.liftFin m)

theorem kernel :
    Word Γ (fun i => matrix (b i) (Rectangle.rows (E i) (a i) (b i) (g i))) := by
  let l := fun i => Rectangle.translated (E i) (a i) (g i)
  let z := fun i j => (a i j).val
  let cs := fun i => Nonunit.checks (b i) (z i)
  have hc : Num Γ (fun i => (cs i).length) := (d.source.size.mul h.size).congr fun i => by
    simp only [cs,Nonunit.checks,List.length_map,List.length_product,List.length_finRange]
  have hl := translatedRows E a b h d g hg
  let k := fun i => (l i).length
  have hk : Num Γ k := Elimination.count hl
  have hz : Word Γ (fun i => matrix (b i) ((List.finRange (m i)).map (z i))) :=
    d.images.congr fun i => columns_eq _ _ _
  have hx := (d.target.liftFin k).get (hl.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have hy := (h.liftFin k).commutators (t := fun w => m w.1) (fun w => z w.1)
    (hz.liftFin k) (fun w => (l w.1).get w.2) hx
  have ht : Word Γ (fun i => Elimination.rows (cs i) (l i)) :=
    (Elimination.map_rows (p := p) (V := M) (l := l) (cs := cs) (fun _ => id) hk hy).congr
      fun i => by rw [List.map_id]
  apply (Elimination.kernel_with cs (fun i => (axes (b i)).tests) l h.prime hc h.width ht hl).congr
  intro i
  dsimp only [cs]
  rw [Nonunit.tests_checks]
  rfl

theorem selected : Word Γ (fun i => Elimination.result (axes (b i)).tests
    (Rectangle.pick (E i) (a i) (b i) (g i))) := by
  classical
  exact nonzero d.target (fun i => Rectangle.rows (E i) (a i) (b i) (g i))
    (kernel E a b h d g hg) (fun _ x => decide (x ≠ 0)) (fun _ _ => decide_eq_true_eq.to_iff)

variable [∀ i, Finite (M i)] [∀ i, Group.IsPerfect (G i)] [∀ i, IsSimpleRing (E i).coeff]

theorem solve :
    Word Γ (fun i => vector (b i) (Rectangle.solve (E i) (a i) (b i) (g i)).matrix.val) := by
  apply ((selected E a b h d g hg).drop (Num.const _ 1)).congr
  intro i
  let hs := Rectangle.some_pick (E i) (a i) (b i) (g i)
  rw [← Option.some_get hs]
  rfl

end Equations

end GI.RAM.Auxiliary.SingleExponential.Components
