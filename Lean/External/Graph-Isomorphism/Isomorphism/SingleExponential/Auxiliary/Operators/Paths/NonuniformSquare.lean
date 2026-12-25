module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformCell
public import GIMachine.Quartic.Affine.Scalars.Coordinates

@[expose] public section

/-!
# Visibility in matrix coordinates

A square algebra with a numbered matrix-unit basis has a visible product
by the ordinary dot-product rule. This also gives the physical table
when the algebra is represented abstractly by blocks.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt

namespace Square

variable {α : Type} {Γ : Context α} {p n : α → ℕ}
    [∀ i, Fact (p i).Prime] {A : α → Type}
    [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    (b : ∀ i, Basis (Fin (n i * n i)) (ZMod (p i)) (A i))
    (E : ∀ i, A i ≃ₐ[ZMod (p i)] Matrix (Fin (n i)) (Fin (n i)) (ZMod (p i)))
    (hE : ∀ i x k, (b i).repr x k = E i x k.divNat k.modNat)
    (hp : Num Γ p) (hn : Num Γ n)

include hE hn

theorem entry (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (j k : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Coeff Γ (fun i => E i (x i) (j i) (k i)) := by
  let t := fun i => finProdFinEquiv (j i, k i)
  have ht : Num Γ (fun i => (t i).val) := hk.add (hn.mul hj)
  apply (basis_residue (c := b) (v := x) hx (r := t) ht).congr
  intro i
  rw [hE]
  exact congrArg (fun z => E i (x i) z.1 z.2) (finProdFinEquiv.symm_apply_apply (j i,k i))

include hp

theorem one : Word Γ (fun i => vector (b i) 1) := by
  let m := fun i => n i * n i
  let k := fun z : Σ i, Fin (m i) => z.2
  obtain ⟨hr, hc⟩ := View.split k (hn.liftFin m) (Num.finIndex Γ m)
  refine pack_residues b (fun _ => 1) (hn.mul hn) ?_
  apply (Coeff.iteEq hr hc (Coeff.one (hp.liftFin m)) (Coeff.zero _ _)).congr
  intro z
  simp only [k, hE, map_one, Matrix.one_apply, Fin.val_inj]

theorem product (x y : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i))) :
    Word Γ (fun i => vector (b i) (x i * y i)) := by
  let m := fun i => n i * n i
  let w := fun z : Σ i, Fin (m i) => n z.1
  let k := fun z : Σ i, Fin (m i) => z.2
  obtain ⟨hr, hc⟩ := View.split k (hn.liftFin m) (Num.finIndex Γ m)
  have atIndex := entry
    (p := fun z : Σ z : Σ i, Fin (m i), Fin (w z) => p z.1.1)
    (n := fun z => n z.1.1) (A := fun z => A z.1.1)
    (fun z => b z.1.1) (fun z => E z.1.1) (fun z => hE z.1.1)
    ((hn.liftFin m).liftFin w)
  have t := Num.finIndex (Γ.bindFin m) w
  have left := atIndex (fun z => x z.1.1) ((hx.liftFin m).liftFin w)
    (fun z => (k z.1).divNat) Sigma.snd (hr.liftFin w) t
  have right := atIndex (fun z => y z.1.1) ((hy.liftFin m).liftFin w)
    Sigma.snd (fun z => (k z.1).modNat) t (hc.liftFin w)
  refine pack_residues b (fun i => x i * y i) (hn.mul hn) ?_
  refine (Coeff.sum (x := fun z j =>
    E z.1 (x z.1) (k z).divNat j * E z.1 (y z.1) j (k z).modNat)
    (hp.liftFin m) (hn.liftFin m) (left.mul right ((hp.liftFin m).liftFin w))).congr ?_
  intro z
  rw [hE, map_mul, Matrix.mul_apply]

theorem visible : Nonunit.Visible Γ b := by
  refine ⟨hp, hn.mul hn, one b E hE hp hn, ?_⟩
  intro β Δ e inc x y hx hy
  exact product (A := fun i => A (e i)) (n := fun i => n (e i))
    (fun i => b (e i)) (fun i => E (e i)) (fun i => hE (e i))
    (hp.weaken inc) (hn.weaken inc) x y hx hy

end Square

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
