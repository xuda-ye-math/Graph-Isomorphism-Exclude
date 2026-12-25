module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Partial
public import GIMachine.Quartic.Elimination.Solve
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# Visible partial equations

The homogeneous row calculation accepts an arbitrary source list and
an arbitrary target probe family. Only their entries are read by the
machine. Normalization uses the first nonzero homogeneous coefficient.
-/

namespace GI.RAM.Quartic.Elimination

open Formula GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (xs : ∀ i, List (V i)) (cs ts : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i)))
    (b : ∀ i, V i)
    (hp : Num Γ p) (hc : Num Γ (fun i => (cs i).length))
    (hd : Num Γ (fun i => (ts i).length))
    (hx : Word Γ (fun i => rows (cs i) (xs i)))
    (ht : Word Γ (fun i => rows (ts i) (xs i)))
    (hb : Word Γ (fun i => row (ts i) (b i)))

include hp ht hb in
theorem partialEquations :
    Word Γ (fun i => rows (Partial.equations (ts i) (b i))
      (Partial.augment (ZMod (p i)) (xs i))) := by
  let eqs := fun i => equations (ts i) LinearMap.id (b i)
  have h0 : Word Γ (fun i => row (eqs i) (1,0)) :=
    (neg_row hp hb).congr fun _ => (equation_start ..).symm
  have h1 : Word Γ (fun i => rows (eqs i)
      ((xs i).map (LinearMap.inr (ZMod (p i)) (ZMod (p i)) (V i)))) := by
    apply ht.congr
    intro i
    unfold eqs
    rw [equation_images]
    exact congrArg (rows (ts i)) (List.map_id (xs i)).symm
  exact append_rows (singleton h0) h1

include hp hc hd hx ht hb in
theorem partialSolution :
    Word Γ (fun i => row (cs i) (Partial.pick (xs i) (ts i) (b i))) := by
  have h : Word Γ (fun i => rows (lifted (cs i)) (Partial.rows (xs i) (ts i) (b i))) :=
    kernel_with (fun i => Partial.equations (ts i) (b i)) (fun i => lifted (cs i))
      (fun i => Partial.augment (ZMod (p i)) (xs i)) hp
      (hd.congr fun _ => (List.length_map _).symm)
      ((hc.add (Num.const _ 1)).congr fun _ => (lifted_length _).symm)
      (partialEquations xs ts b hp ht hb) (augmented_word hp hc hx)
  exact Nonunit.default_zero cs (fun i => Partial.solve (xs i) (ts i) (b i))
    hc (normalize hp hc h)

end GI.RAM.Quartic.Elimination
