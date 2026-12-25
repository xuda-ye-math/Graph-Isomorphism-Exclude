module

public import Isomorphism.LogSquared.FrameRAM.TailRows

@[expose] public section

/-! # Read one permutation matrix on the paired passive domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding
open GI.RAM.Quartic.Elimination GI.RAM.QuarticProjection
namespace Tail
variable {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    {S : α → Type} [∀ i, Group (S i)] {u : ∀ i, S i →* Perm (n i)}
    {ψ : ∀ i, S i →* Perm (m i)}

theorem column (hm : Num Γ m) (g : ∀ i, S i × S i)
    (hg : Scan.Table Γ (fun i => (grid (ψ i)).toPerm (g i)))
    (j : ∀ i, Fin (m i*m i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => row (coords (m i)).tests
      ((matrix (ψ i)).act (g i) (basis (m i) (j i)))) := by
  let y := fun i => (grid (ψ i)).act (j i) (g i)
  have hy : Num Γ (fun i => (y i).val) := by
    have h := (hg.inv (hm.mul hm)).apply (j := j) hj
    apply h.congr
    intro i
    rw [← map_inv,RightAction.toPerm_apply,inv_inv]
  apply (Nonunit.basis_row (p := fun _ => 2) (n := fun i => m i*m i) (V := fun i => space (m i))
    (fun i => basis (m i)) y (Num.const Γ 2) (hm.mul hm) hy).congr
  intro i
  simp only [basis,Pi.basisFun_apply,matrix,permutation_single,y]

set_option maxHeartbeats 350000 in
theorem images (hm : Num Γ m) (g : ∀ i, S i × S i)
    (hg : Scan.Table Γ (fun i => (grid (ψ i)).toPerm (g i))) :
    Word Γ (fun i => rows (coords (m i)).tests
      ((coords (m i)).gens.map ((matrix (ψ i)).act (g i)))) := by
  let l := fun i => List.finRange (m i*m i)
  let k := fun i => (l i).length
  have hk : Num Γ k := (hm.mul hm).congr fun _ => List.length_finRange.symm
  have ix : Num (Γ.bindFin k) (fun z => ((l z.1).get z.2).val) :=
    (Num.finIndex Γ k).congr fun _ => by
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have h := column (Γ := Γ.bindFin k) (m := fun z => m z.1) (S := fun z => S z.1) (ψ := fun z => ψ z.1) (hm.liftFin k)
    (fun z => g z.1) (hg.liftFin k) (fun z => (l z.1).get z.2) ix
  have out := map_rows (Γ := Γ) (p := fun _ => 2) (V := fun i => space (m i))
    (cs := fun i => (coords (m i)).tests) (I := fun i => Fin (m i*m i)) (l := l)
    (fun i j => (matrix (ψ i)).act (g i) (basis (m i) j)) hk h
  refine out.congr (fun i => congrArg (rows (coords (m i)).tests) ?_)
  rw [show (coords (m i)).gens = (l i).map (basis (m i)) from rfl,List.map_map]
  rfl

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
