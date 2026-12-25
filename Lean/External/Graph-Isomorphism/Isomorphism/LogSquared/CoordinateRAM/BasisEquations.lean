module

public import Isomorphism.LogSquared.CoordinateRAM.FixedOutput
public import Isomorphism.LogSquared.CoordinateRAM.StartForms

@[expose] public section

/-! # The rows of a stabilizer equation are the columns of the action minus identity -/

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

variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
include hc hn

theorem evalBasis : FormList Γ c (fun i => (b i).dualBasis)
    (fun i => (List.ofFn (b i)).map (Dual.eval (K i) (V i))) := by
  apply (startingForms (b := fun i => (b i).dualBasis) hc hn).transport
  intro i
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  apply LinearMap.ext
  intro f
  exact ((b i).dualBasis.dualBasis_apply j f).trans ((b i).dualBasis_repr f j)

theorem differenceRows
    (ha : Grid Γ c (fun i r j => GI.LogSquared.Coordinates.Native.TensorIndex.entry (b i) (a i) r j)) :
    FormList Γ c (fun i => (b i).dualBasis)
      (fun i => (List.ofFn (b i)).map (fun x => Dual.eval (K i) (V i) (a i x - x))) := by
  let g := fun i j => Dual.eval (K i) (V i) (a i (b i j) - b i j)
  have v : Grid Γ c (fun i r j => g i r ((b i).dualBasis j)) := by
    intro β Δ e u r j hr hj
    have w := (startingForms (b := b) hc hn).grid e u
      (fun z => (j z).cast List.length_ofFn.symm) r hj hr
    have w' : Scalar Δ (fun z => c (e z))
        (fun z => (b (e z)).dualBasis (j z) (b (e z) (r z))) := by
      apply Word.congr w
      intro z
      simp only [List.get_eq_getElem,List.getElem_ofFn]
      rfl
    apply (sub_row (ds := fun z => (Coordinates.fromBasis (c (e z))).tests)
      (x := fun z => GI.LogSquared.Coordinates.Native.TensorIndex.entry (b (e z)) (a (e z)) (j z) (r z))
      (y := fun z => (b (e z)).dualBasis (j z) (b (e z) (r z)))
      (hc.prime.weaken u) (ha e u j r hj hr) w').congr
    intro z
    apply congrArg (row (Coordinates.fromBasis (c (e z))).tests)
    change _ = (b (e z)).dualBasis (j z) (a (e z) (b (e z) (r z)) - b (e z) (r z))
    simp only [map_sub,Basis.dualBasis_apply,GI.LogSquared.Coordinates.Native.TensorIndex.entry]
  apply (ofFunction (b := fun i => (b i).dualBasis) g hn (@v)).transport
  intro i
  rw [List.map_ofFn]
  rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
