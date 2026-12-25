module

public import Isomorphism.LogSquared.CoordinateRAM.FormBuild

@[expose] public section

/-! # Both matrix and fourfold product outputs have the same evaluation interface -/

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

open GI.LogSquared.Classical.Twist.Data
variable [∀ i, FiniteDimensional (K i) (V i)]

def PairedList (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (t : ∀ i, List (Fourth (K i) (Dual (K i) (V i)))) : Prop :=
  FormList Γ c (fun i => square (square (b i))) (fun i => (t i).map (pairing (K i) (V i)))

theorem viaUnpair {s : ∀ i, List (Dual (K i) (Fourth (K i) (V i)))}
    (h : FormList Γ c (fun i => square (square (b i))) s) :
    PairedList Γ c b (fun i => unpair (s i)) := by
  apply h.transport
  intro i
  simp [unpair,List.map_map,Function.comp_def]

theorem viaDualProducts {s : ∀ i, List (Dual (K i) (V i))}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (h : FormList Γ c b s) :
    PairedList Γ c b (fun i => dualProducts (s i)) := by
  let x := fun i r j => (s i).get r (b i j)
  have root : Grid Γ c (fun i => doubled (x i)) :=
    doubleGrid (t := x) hc h.count hn h.grid
  have grid : Grid Γ c (fun i => doubled (doubled (x i))) :=
    doubleGrid (t := fun i => doubled (x i)) hc (h.count.mul h.count) (hn.mul hn) root
  let f := fun i j => pairing (K i) (V i) (twice (K i) (twice (K i) (s i).get) j)
  have t := h.count.mul h.count
  have h' : FormList Γ c (fun i => square (square (b i))) (fun i => List.ofFn (f i)) := by
    refine ofFunction (b := fun i => square (square (b i))) f (t.mul t) ?_
    intro β Δ e u r j hr hj
    exact Word.congr (grid e u r j hr hj) fun z =>
      congrArg (row (Coordinates.fromBasis (c (e z))).tests) (paired (b (e z)) (s (e z)).get (r z) (j z)).symm
  apply h'.transport
  intro i
  dsimp only
  rw [← ordered (s i),List.map_ofFn]
  rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
