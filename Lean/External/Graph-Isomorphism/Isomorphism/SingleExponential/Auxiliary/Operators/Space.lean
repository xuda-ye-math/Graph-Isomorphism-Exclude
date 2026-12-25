module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Saturation
public import Isomorphism.SingleExponential.Auxiliary.Basis.Operators
public import GIReduce.Auxiliary.SingleExponential.Operators.Space
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Extension-field dimensions and embeddings

The ordered scalar images give the scalar degree, multiplication
matrices for saturation and the final identity line. The prime basis
of the result comes with both coordinate conversion directions.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM Equiv
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.Escape

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {X G F A : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, G i →* Perm (X i)}
    {ρ : ∀ i, G i →* A i ≃ₐ[F i] A i} {l : ∀ i, List (G i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Input Γ d π ρ l b)
include h

open GI.Position.Batches (rowEndBasis)
open MulOpposite

theorem leftMatrix (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector (rowEndBasis (b i)) (op (LinearMap.mulLeft (ZMod (p i)) (x i)))) := by
  apply h.space.pack
  apply h.space.collect
  have c := h.algebra.liftFin n
  exact c.mul (fun z => x z.1) (fun z => b z.1 z.2) (hx.liftFin n)
    (c.entry Sigma.snd (Num.finIndex Γ n))

theorem leftMatrices (x : ∀ i, List (A i)) (hx : Word Γ (fun i => matrix (b i) (x i))) :
    Word Γ (fun i => matrix (rowEndBasis (b i))
      ((x i).map fun r => op (LinearMap.mulLeft (ZMod (p i)) r))) := by
  let k := fun i => (x i).length
  exact list_map (l := x) (b := fun i => rowEndBasis (b i))
    (f := fun i r => op (LinearMap.mulLeft (ZMod (p i)) r)) (Elimination.count hx)
    ((h.liftFin k).leftMatrix (fun z => (x z.1).get z.2) (h.space.entries hx))

variable {m : α → ℕ} (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (F i))
    (ha : Word Γ (fun i => matrix (b i) (scalarRows (a i) (A i))))
include ha

omit h [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)] in
theorem scalarDegree : Num Γ m :=
  (Elimination.count ha).congr fun i => by
    simp only [scalarRows,Coordinates.fromBasis,List.length_map,List.length_finRange]

theorem operatorRows :
    Word Γ (fun i => matrix (rowEndBasis (b i)) ((operators (a i) (ρ i) (l i)).map op)) := by
  apply (Elimination.append_rows h.matrices (h.leftMatrices _ ha)).congr
  intro i
  rw [operators,List.map_append,List.map_map,List.map_map,scalarRows,List.map_map]
  rfl

theorem nativeDimension (U : ∀ i, Submodule (F i) (A i)) (x : ∀ i, List (A i))
    (eq : ∀ i, rowSpan (ZMod (p i)) (x i) = (U i).restrictScalars (ZMod (p i)))
    (hx : Word Γ (fun i => matrix (b i) (x i))) :
    Num Γ (fun i => finrank (F i) (U i)) := by
  have hm := scalarDegree a ha
  have r := Elimination.dimension x (fun i => axes (b i)) h.space.prime h.space.width hx
  apply (Atom.Prime.divide r hm).congr
  intro i
  have pos : 0 < m i := by
    let _ := Module.Finite.of_basis (a i)
    simpa only [Module.finrank_eq_card_basis (a i),Fintype.card_fin] using
      Module.finrank_pos (R := ZMod (p i)) (M := F i)
  rw [eq,native_rank (a i),Nat.mul_div_cancel_left _ pos]

variable (z : ∀ i, A i) (hz : Word Γ (fun i => vector (b i) (z i)))
include hz

theorem orbitMatrix :
    Word Γ (fun i => matrix (b i) (orbitRows (a i) (b i) (ρ i) (l i) (z i))) :=
  h.space.saturate (fun i => operators (a i) (ρ i) (l i)) (h.operatorRows a ha) z hz

theorem rank : Num Γ (fun i => finrank (F i) (orbit (ρ i) (z i))) :=
  h.nativeDimension a ha (fun i => orbit (ρ i) (z i))
    (fun i => orbitRows (a i) (b i) (ρ i) (l i) (z i))
    (fun i => orbit_span (a i) (b i) (ρ i) (l i) (z i) (h.top i)) (h.orbitMatrix a ha z hz)

theorem embedding :
    Map Γ (fun i => (testBasis (a i) (b i) (ρ i) (z i) (l i) (h.top i)).2) b
      (fun i => ((test (ρ i) (z i)).restrictScalars (ZMod (p i))).subtype) :=
  h.space.embedded (fun i => (test (ρ i) (z i)).restrictScalars (ZMod (p i)))
    (fun i => testRows (a i) (b i) (ρ i) (z i) (l i))
    (fun i => test_span (a i) (b i) (ρ i) (z i) (l i) (h.top i))
    (Elimination.append_rows (h.orbitMatrix a ha z hz) ha)

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
