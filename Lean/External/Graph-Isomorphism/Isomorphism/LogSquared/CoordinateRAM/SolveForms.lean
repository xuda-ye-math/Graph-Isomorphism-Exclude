module

public import Isomorphism.LogSquared.CoordinateRAM.PivotCut
public import GIReduce.LogSquared.Coordinates.SolveOrder

@[expose] public section

/-! # Solve any prefix in the same fixed space as the full system -/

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

open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Coordinates.Native.Constraints
variable [∀ i, DecidableEq (K i)] {fs : ∀ i, List (Dual (K i) (Dual (K i) (V i)))}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (w : FormList Γ c b s)
    (hf : FormList Γ c (fun i => (b i).dualBasis) fs)
include hc hn w hf

theorem solvePrefix {l : α → ℕ} (hl : Num Γ l) (le : ∀ i, l i ≤ (fs i).length) :
    FormList Γ c b (fun i => solve (s i) ((fs i).take (l i))) := by
  let g := fun i j => solve (s i) ((fs i).take j)
  refine sweep hc hn hl g ?_ ?_ ?_
  · exact w.transport fun i => by simp [g,GI.LogSquared.Classical.Twist.Data.solve]
  · intro i j _
    simp only [g,solve_length]
  · intro β Δ e u r hr v
    let z := fun i => (r i).castLE (le (e i))
    apply FormList.transport _ (fun i => (step (s (e i)) (fs (e i)) (z i)).symm)
    refine pivotCut (c := fun i => c (e i)) (b := fun i => b (e i))
      (f := fun i => (fs (e i)).get (z i)) (hc.weaken u) (hn.weaken u) ?_ v
    intro γ Θ a t j hj
    exact hf.grid _ (chain u t) (fun i => z (a i)) j (hr.weaken t) hj

theorem solveAll : FormList Γ c b (fun i => solve (s i) (fs i)) := by
  apply (solvePrefix hc hn w hf hf.count (fun _ => le_rfl)).transport
  intro i
  rw [List.take_length]

theorem usefulBit (r : ∀ i, Fin (fs i).length) (hr : Num Γ (fun i => (r i).val)) :
    Num Γ (fun i => bit (useful (s i) (fs i) (r i) = true)) := by
  have v := solvePrefix hc hn w hf hr (fun i => (r i).isLt.le)
  have hx : Entries Γ c (fun i => (b i).dualBasis) (fun i => (fs i).get (r i)) := by
    intro β Δ e u j hj
    exact hf.grid e u (fun i => r (e i)) j (hr.weaken u) hj
  apply (bit_not (noPivot hc hn (@hx) v)).congr
  intro i
  simp [useful,Option.isSome_iff_ne_none]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
