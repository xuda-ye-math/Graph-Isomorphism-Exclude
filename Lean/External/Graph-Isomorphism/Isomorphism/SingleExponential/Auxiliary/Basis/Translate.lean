module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Products

@[expose] public section

/-!
# A right translate in the same row coordinates
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic Module

theorem movedRows {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)
    (l : ∀ i, List (A i)) (x : ∀ i, A i)
    (hl : Word Γ (fun i => matrix (b i) (l i))) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => matrix (b i) ((l i).map (LinearMap.mulRight (ZMod (p i)) (x i)))) := by
  let m i := (l i).length
  have a := Elimination.all_rows h.width hl
  have v := (h.liftFin m).mul (fun i => (l i.1).get i.2) (fun i => x i.1) a (hx.liftFin m)
  exact Elimination.map_rows (p := p) (V := A) (cs := fun i => (axes (b i)).tests) (l := l)
    (fun i => LinearMap.mulRight (ZMod (p i)) (x i)) (Elimination.count hl) v

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
