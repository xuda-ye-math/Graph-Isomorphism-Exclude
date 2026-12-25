module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankSmall

@[expose] public section

/-! # Read a product of local orders with a cutoff before any large unary expansion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Locate.Branch

theorem cappedProduct {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (l : ∀ i, List (X i)) (full : ∀ i x, x ∈ l i) (distinct : ∀ i, (l i).Nodup)
    (f : ∀ i, X i → ℕ) {c : α → ℕ} (hc : Num Γ c) (hn : Num Γ (fun i => (l i).length))
    (hf : Num (Γ.bindFin fun i => (l i).length) (fun z => f z.1 ((l z.1).get z.2))) :
    Num Γ (fun i => min (c i) (∏ x, f i x)) := by
  let n := fun i => (l i).length
  let t := fun i j => (((l i).map (f i)).take j).prod
  let w := fun i j => ones (min (c i) (t i j))
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion (Γ.bindFin n) Δ id := ⟨some,fun _ _ => rfl⟩
  have first : Word Γ (fun i => w i 0) :=
    (Cap.minimum hc (Num.const Γ 1)).ones.congr fun i => by simp [w,t]
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    have prev : Num Δ (fun z => min (c z.1) (t z.1 z.2.val)) := Word.input Δ none
    apply (Cap.minimum ((hc.liftFin n).weaken inc) ((hf.weaken inc).mul prev)).ones.congr
    intro z
    have hz : z.2.val < ((l z.1).map (f z.1)).length := by rw [List.length_map]; exact z.2.isLt
    simp only [w,t,id_eq,cap_mul,List.prod_take_succ _ z.2.val hz,List.getElem_map,
      List.get_eq_getElem]
    rw [Nat.mul_comm]
  have loop : Num Γ (fun i => min (c i) (t i (n i))) :=
    Word.iterateFin (v := w) first hn step hc (by
      intro i j _
      rw [show w i j = ones _ from rfl,ones_length]
      exact min_le_left _ _)
  apply loop.congr
  intro i
  have all : (l i).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (full i x)
  unfold t n
  rw [List.take_of_length_le (by simp),← List.prod_toFinset _ (distinct i),all]

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
