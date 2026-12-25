module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreVisible
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAllowance

@[expose] public section

/-! # Compute the restoration transversal from the two generator lists -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


theorem lists (hm : Num Γ (fun i => (x i).points.length))
    (hb : Allowance Γ x)
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (hk : PermList Γ (fun i => (kernelRows (x i) (r := r i) (z i)).map (perm z i)))
    (hs : PermList Γ (fun i => (selected (x i) (h i) (main i) (z i)).generators.map (perm z i))) :
    Lists h main z Γ := by
  obtain ⟨n,hb,le⟩ := hb
  let k := fun i => joined (x i) (h i) (main i) (z i)
  let D := fun i => points (x i) (z i)
  have hg : PermList Γ (fun i => (internal (z i).generators).map (perm z i)) :=
    Word.congr (Pullback.parts (fun i => (x i).stabilizerAction) z hm hz).1 fun i =>
      congrArg (Codec.permutation _).list.put (ordered (x i) (z i)).symm
  have hj : PermList Γ (fun i => (k i).map (perm z i)) :=
    Word.congr (hk.append hs) fun _ => congrArg (Codec.permutation _).list.put (List.map_append ..).symm
  have matchers : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (listGroup (k i)))
      (fun _ => QuotientGroup.mk 1) (perm z) :=
    SelectionRAM.coset_matches (perm z) (fun i => faithful (x i) (z i)) k hm hj
  refine ⟨hk,?_⟩
  have found := Solvable.Selection.tails_word (fun i => listGroup (k i)) (perm z)
      (fun i => internal (z i).generators)
      (fun i => Sift.fastMember (D i).ρ (D i).points (k i))
      (fun i => Sift.fastMember_correct _ (D i).faithful _ (D i).covers (k i))
      hm hb hg (fun i => (index (x i) (h i) (main i) (z i)).trans (le i)) matchers
  apply Word.congr found
  intro i
  exact congrArg (Codec.permutation _).list.put
    (congrArg (List.map (⇑(perm z i))) (same h main z le i))

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
