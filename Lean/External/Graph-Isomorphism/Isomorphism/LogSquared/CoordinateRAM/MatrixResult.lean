module

public import Isomorphism.LogSquared.CoordinateRAM.SquareTables
public import Isomorphism.LogSquared.CoordinateRAM.PairedList
public import GIReduce.LogSquared.Coordinates.MatrixSearch

@[expose] public section

/-! # Read the fourth-power output in exactly the displayed order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.Faithful (Perm)
variable {H G J : α → Type} [∀ i, Group (H i)] [∀ i, Group (G i)] [∀ i, Group (J i)]
    {table : ∀ i, List (H i)} {ρ : ∀ i, H i →* (V i ≃ₗ[K i] V i)}
    {m : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
include hc hn

open GI.LogSquared.Coordinates.Native
variable [∀ i, FiniteDimensional (K i) (V i)] [∀ i, DecidableEq (K i)] [∀ i, Finite (J i)]
    {A : α → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, MulAction (H i) (A i)]
    {μ : ∀ i, H i →* J i} {gens : ∀ i, List (G i)} {l : ∀ i, List (A i)}
    (hm : Num Γ m) (inv : InverseTable Γ c b π u Q)
    (hg : PermList Γ (fun i => (gens i).map (u i)))
    (hl : Num Γ (fun i => (table i).length)) (act : TableAction Γ c b table ρ)
    (bound : ∀ i, MatrixSearch.Bound (ρ i) (Q i) (table i) (l i) (μ i))
include hm inv hg hl act bound

theorem matrixResult
    (hi : Num Γ (fun i => (MatrixSearch.labels (l i) (finrank (K i) (V i))).length))
    (fixes : FixesItem Γ table (fun i => MatrixSearch.labels (l i) (finrank (K i) (V i)))) :
    PairedList Γ c b (fun i => MatrixSearch.result (b i) (ρ i) (Q i) (table i)
      (l i) ((gens i).map (π i))) := by
  have rank : Num Γ (fun i => finrank (K i) (V i)) :=
    hn.congr fun i => ((finrank_eq_card_basis (b i)).trans (Fintype.card_fin _)).symm
  have h₂ := hn.mul hn
  have h₄ := h₂.mul h₂
  have rows := viaDualProducts (b := b) hc hn (startingForms hc hn)
  unfold MatrixSearch.result
  apply viaUnpair
  refine indexedOutput (b := fun i => TensorIndex.square (TensorIndex.square (b i)))
    (ρ := fun i => squareAction (squareAction (ρ i))) (table := table)
    (items := fun i => MatrixSearch.labels (l i) (finrank (K i) (V i)))
    (v := fun i => products (K i) (products (K i) (List.ofFn (b i))))
    (s := fun i => (dualProducts (List.ofFn (b i).dualBasis)).map (pairing (K i) (V i)))
    (Q := fun i => squareRight (squareRight (Q i))) (π := π) (u := u) (gens := gens)
    hc h₄ hl ?_ (@fixes) rows hi hm ?_ hg (Cap.fixed_power rank (768 + 8 * GI.CFSG.Scale.outerPower))
    (fun i => MatrixSearch.products_eq (b i)) μ
    (fun i => fourth_lifts (Q i) (μ i) (ρ i) (bound i).align) (fun i => (bound i).spans)
    (fun i => (bound i).full) (fun i => tuples_all (bound i).all _)
    (fun i => products_span (products_span (SlotFrame.spanning (b i))))
    (fun i => GI.LogSquared.Models.paired_spans (SlotFrame.spanning (b i).dualBasis))
    (fun i => (bound i).limit)
  · intro β Δ e t j hj r s hr hs
    exact squareTable (b := fun i => TensorIndex.square (b i)) (table := table)
      (ρ := fun i => squareAction (ρ i)) hc h₂ (squareTable hc hn (@act)) e t j hj r s hr hs
  · intro β Δ e t g h r s hr hs
    exact squareInverse (b := fun i => TensorIndex.square (b i)) (π := π) (u := u)
      (Q := fun i => squareRight (Q i)) hc h₂ (squareInverse hc hn (@inv)) e t g h r s hr hs

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
