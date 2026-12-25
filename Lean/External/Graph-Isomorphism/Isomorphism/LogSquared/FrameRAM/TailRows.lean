module

public import Isomorphism.LogSquared.FrameRAM.TailExact
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Expanded
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-! # Binary diagonal coordinates and their permutation images -/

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

theorem atPoint (hm : Num Γ m) {x : ∀ i, Fin (m i * m i)}
    (hx : Num Γ (fun i => (x i).val)) :
    Coeff (p := fun _ => 2) Γ (fun i => flag (m i) (x i)) := by
  have h₁ := Focus.first (k := m) (w := x) hm hx
  have h₂ := Focus.second (k := m) (w := x) hm hx
  apply (Coeff.iteEq h₁ h₂ (Coeff.one (Num.const Γ 2)) (Coeff.zero Γ _)).congr
  intro i
  simp [flag,marked,diagonalColor,Fin.ext_iff]

theorem binary (hm : Num Γ m) (v : ∀ i, Perm (m i*m i)) (hv : Scan.Table Γ v) :
    Word Γ (fun i => row (coords (m i)).tests (fun x => flag (m i) (v i x))) := by
  let l := fun i => List.finRange (m i*m i)
  let k := fun i => (l i).length
  have hk : Num Γ k := (hm.mul hm).congr fun _ => List.length_finRange.symm
  have ix : Num (Γ.bindFin k) (fun z => ((l z.1).get z.2).val) :=
    (Num.finIndex Γ k).congr fun _ => by
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have c := atPoint (hm.liftFin k) (x := fun z => v z.1 ((l z.1).get z.2))
    ((hv.liftFin k).apply (j := fun z => (l z.1).get z.2) ix)
  apply (Coeff.write_vector (cs := l) (v := fun i x => flag (m i) (v i x)) hk c).congr
  intro i
  simp only [row,values,coords,Coordinates.fromBasis,List.map_map,Function.comp_def,
    Module.Basis.coord_apply,basis,Pi.basisFun_repr]
  rfl

set_option maxHeartbeats 550000 in
theorem difference (hm : Num Γ m) (g : ∀ i, S i × S i)
    (hg : Scan.Table Γ (fun i => (grid (ψ i)).toPerm (g i))) :
    Word Γ (fun i => row (coords (m i)).tests (delta (ψ i) (g i))) := by
  apply sub_row (p := fun _ => 2) (V := fun i => space (m i))
    (ds := fun i => (coords (m i)).tests) (Num.const Γ 2)
  · exact binary hm (fun i => (grid (ψ i)).toPerm (g i)) hg
  · exact binary hm (fun _ => 1) (Scan.Table.identity (hm.mul hm))

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
