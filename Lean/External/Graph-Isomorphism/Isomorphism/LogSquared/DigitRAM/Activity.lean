module

public import Isomorphism.LogSquared.DigitRAM.Read

@[expose] public section

/-! # Read the affine permutations on the powered local fibres -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Station
variable (s : Station)
open GI.RAM.QuarticProjection (localNumber)
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.Quartic
namespace Read
variable {q : α → Station} (h : Read Γ q)
include h

theorem atPoint (a : ∀ i, (q i).W)
    (ha : Scan.Table Γ (fun i => (q i).source (a i)))
    (x : ∀ i, Fin (q i).t.q) (hx : Num Γ (fun i => (x i).val))
    (j : ∀ i, Fin (q i).width) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((q i).act (a i) (finProdFinEquiv (x i,j i))).val) := by
  let R := fun i => localNumber (q i).t
  let y := fun i => (a i).val.1.outer (x i)
  have b := h.blocks.add (h.blocks.mul h.degree)
  obtain ⟨l,r⟩ := GI.RAM.QuarticProjection.Cyclic.blocks
    (u := fun i => (q i).t.faithful) (fun i => (a i).val) b ha
  have hy := (outer R (fun i => (a i).val.1) h.blocks l).apply (j := x) hx
  have left := local_table R (fun i => (a i).val.1) y h.blocks h.degree hy l
  have right := local_table R (fun i => (a i).val.2) y h.blocks h.degree hy r
  have t : Scan.Table Γ (fun i => (q i).J.cover.group.subtype
      ((q i).shift (a i) (y i) (j i))) := by
    apply Word.congr ((left.mul (h.root j hj) h.degree).mul (right.inv h.degree) h.degree)
    intro i
    change _ = (Codec.permutation (q i).J.degree).put
      ((q i).J.cover.group.subtype ((q i).shift (a i) (y i) (j i)))
    rw [Station.shift,map_mul,map_mul,map_inv]
    rfl
  let z := fun i => (q i).target (a i) (y i) (j i)
  have hz := h.index _ t z (fun i => hit _ _ _ _)
  apply (Focus.indexPair y z h.size hy hz).congr
  intro i
  rw [point]

theorem action (a : ∀ i, (q i).W)
    (ha : Scan.Table Γ (fun i => (q i).source (a i))) :
    Scan.Table Γ (fun i => (q i).act (a i)) := by
  let n := fun i => (q i).dim
  let z := fun i : Σ i, Fin (n i) =>
    (finProdFinEquiv.symm i.2 : Fin (q i.1).t.q × Fin (q i.1).width)
  have hz := Num.finIndex Γ n
  apply Scan.table h.dim
  apply ((h.liftFin n).atPoint (fun i => a i.1) (ha.liftFin n)
    (fun i => (z i).1) (Focus.first (w := Sigma.snd) (h.size.liftFin n) hz)
    (fun i => (z i).2) (Focus.second (w := Sigma.snd) (h.size.liftFin n) hz)).congr
  intro i
  dsimp only [z]
  rw [Prod.mk.eta,Equiv.apply_symm_apply]
  rfl

end Read
end Station

end GI.LogSquared.DigitRAM
end
