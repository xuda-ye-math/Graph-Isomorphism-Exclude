module

public import Isomorphism.LogSquared.CoordinateRAM.FirstOfFn
public import Isomorphism.LogSquared.CoordinateRAM.PivotHit

@[expose] public section

/-! # Locate a nonzero coordinate of a paired covector by a bounded scan -/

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

variable {x : ∀ i, Dual (K i) (V i)}
open scoped _root_.Classical

theorem nonzeroAxis (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hx : Entries Γ c b x) (ne : ∀ i, x i ≠ 0) :
    ∃ j : ∀ i, Fin (n i), Num Γ (fun i => (j i).val) ∧ ∀ i, x i (b i (j i)) ≠ 0 := by
  let q := fun i v => decide (x i v ≠ 0)
  have hit (i : α) : ∃ y, (List.ofFn (b i)).find? (q i) = some y := by
    apply Option.ne_none_iff_exists'.mp
    intro e
    apply ne i
    apply (b i).ext
    intro j
    by_contra hz
    exact List.find?_eq_none.mp e (b i j) (List.mem_ofFn.mpr ⟨j,rfl⟩) (decide_eq_true hz)
  choose y hy using hit
  obtain ⟨j,hj,eq⟩ := CoverPlay.firstOfFn (f := fun i => ⇑(b i)) (q := q) (g := y) hn
    (fun e u r hr => scalarTest (z := fun i => x (e i) (b (e i) (r i)))
      (hc.weaken u) (hx e u r hr)) hy
  refine ⟨j,hj,fun i => ?_⟩
  rw [eq]
  exact of_decide_eq_true (List.find?_some (p := q i) (hy i))

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
