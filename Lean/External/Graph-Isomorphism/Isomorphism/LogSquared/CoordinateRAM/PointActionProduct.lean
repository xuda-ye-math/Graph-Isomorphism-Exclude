module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOperator
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Columns

@[expose] public section

/-! # Multiply local coefficients over the displayed slots in bounded space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

theorem fieldProduct {X : α → Type} [∀ i, Fintype (X i)]
    (h : Nonunit.Visible Γ b) (l : ∀ i, List (X i))
    (hl : ∀ i, Listing (l i)) (hn : Num Γ (fun i => (l i).length))
    (f : ∀ i, X i → K i)
    (hf : Word (Γ.bindFin fun i => (l i).length) (fun z =>
      row (Coordinates.fromBasis (b z.1)).tests (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (∏ x, f i x)) := by
  let n := fun i => (l i).length
  let ds := fun i => (Coordinates.fromBasis (b i)).tests
  let t := fun i j => (((l i).map (f i)).take j).prod
  let w := fun i j => row (ds i) (t i j)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion (Γ.bindFin n) Δ id := ⟨some,fun _ _ => rfl⟩
  have first : Word Γ (fun i => w i 0) := h.one.congr fun i => by simp [w,t,ds]
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    have prev : Word Δ (fun z => w z.1 z.2.val) := Word.input Δ none
    apply (((h.liftFin n).weaken inc).mul (fun z => t z.1 z.2.val)
      (fun z => f z.1 ((l z.1).get z.2)) prev (hf.weaken inc)).congr
    intro z
    have hz : z.2.val < ((l z.1).map (f z.1)).length := by rw [List.length_map]; exact z.2.isLt
    simp only [w,t,List.prod_take_succ _ z.2.val hz,List.getElem_map,List.get_eq_getElem]
    rfl
  have cap := (h.width.add (Num.const _ 1)).add (h.width.mul h.prime)
  apply (Word.iterateFin (v := w) first hn step cap (fun i j _ =>
    Coeff.vector_length (ds i) (fun c => c (t i j)))).congr
  intro i
  classical
  unfold w t
  rw [List.take_of_length_le (by simp),← List.prod_toFinset _ (hl i).nodup,(hl i).univ]

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
