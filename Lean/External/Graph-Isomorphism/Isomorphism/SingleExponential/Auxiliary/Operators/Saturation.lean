module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Input
public import GIReduce.Auxiliary.SingleExponential.Operators.Saturation
public import GIMachine.Quartic.Affine.Operators.Saturate

@[expose] public section

/-!
# Saturating a seed by displayed endomorphisms

The traversal stores an echelon basis after every positive round.
Its capacity depends on the ambient dimension and the prime, even
when the orbit of the seed is much larger.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM.Shown

open Formula First GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches (rowEndBasis)

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    (h : Shown Γ b) (t : ∀ i, List (End (ZMod (p i)) (V i)))
    (ht : Word Γ (fun i => matrix (rowEndBasis (b i)) ((t i).map op)))
include h ht

theorem extendRows (x : ∀ i, List (V i)) (hx : Word Γ (fun i => matrix (b i) (x i))) :
    Word Γ (fun i => matrix (b i) (FiniteAlgebra.extendRows (t i) (x i))) := by
  let k := fun i => (t i).length
  let m := fun z : Σ i, Fin (k i) => (x z.1).length
  have hk : Num Γ k := (Elimination.count ht).congr fun _ => List.length_map _
  have a := (h.endBasis.liftFin k).image (fun _ => op)
    (ht.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have y := (h.liftFin k).entries (hx.liftFin k)
  apply Elimination.append_rows hx
  apply restore
  apply Archive.product t x (fun _ z => z.1 z.2) hk (Elimination.count hx)
  exact ((h.liftFin k).liftFin m).eval (fun z => op ((t z.1.1).get z.1.2)) (a.liftFin m)
    (fun z => (x z.1.1).get z.2) y

private theorem round (x : ∀ i, List (V i)) (hx : Word Γ (fun i => matrix (b i) (x i))) :
    Word Γ (fun i => matrix (b i)
      (FiniteAlgebra.echelon (FiniteAlgebra.extendRows (t i) (x i)) (axes (b i)).tests)) :=
  Elimination.echelon (fun i => (axes (b i)).tests)
    (fun i => FiniteAlgebra.extendRows (t i) (x i)) h.prime h.width (h.extendRows t ht x hx)

theorem saturate (z : ∀ i, V i) (hz : Word Γ (fun i => vector (b i) (z i))) :
    Word Γ (fun i => matrix (b i)
      (FiniteAlgebra.saturate (axes (b i)).tests (t i) [z i] (axes (b i)).tests.length)) := by
  let r := fun i => FiniteAlgebra.saturate (axes (b i)).tests (t i) [z i]
  let v := fun i k => matrix (b i) (r i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun s => v s.1 s.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have c := h.weaken inc
  have cur : Word Δ (fun s => v s.1 s.2) := Word.input Δ none
  have step : Word Δ (fun s => v s.1 (s.2+1)) :=
    c.round (fun s => t s.1) (ht.weaken inc) (fun s => r s.1 s.2) cur
  have start : Word Γ (fun i => v i 0) := Elimination.singleton hz
  exact Word.iterate (v := v) start h.width step
    (Elimination.capacity_num h.prime (h.width.add (Num.const _ 1)) h.width)
    (fun _ _ _ => Operators.saturate_bound ..)

end GI.RAM.Auxiliary.SingleExponential.BasisRAM.Shown
