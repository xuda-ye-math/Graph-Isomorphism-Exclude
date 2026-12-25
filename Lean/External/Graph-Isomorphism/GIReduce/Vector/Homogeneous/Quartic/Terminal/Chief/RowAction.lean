module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.LineOrder
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Listed
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Digits
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.LayerOrder

@[expose] public section

/-!
# Explicit order and action on the product of the line labels

The order is independent of the moving factors and of all vector bases
on the eventual label spaces. The permutation convention uses the inverse
of the generator. The empty product has a single fixed label.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates Decompose.Effective
open scoped Classical

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

def lineRows := indices C.lineCount C.lineSlots

theorem lineRows_positive : 0 < C.lineRows.length := digits_positive _ _

theorem lineRows_bound :
    C.lineRows.length ≤ finrank N.powerBase.K N.V ^ 4 := by
  let l := C.lineSlots.map Subtype.val
  have hn : l.Nodup := C.lineSlots_spec.nodup.map Subtype.val_injective
  have h := Finset.prod_dvd_prod_of_subset l.toFinset Finset.univ
    (fun i => C.nativeDim i ^ 4) (Finset.subset_univ _)
  rw [List.prod_toFinset _ hn,Finset.prod_pow,← C.native_product] at h
  apply Nat.le_of_dvd
  · have := C.nontrivial
    exact pow_pos finrank_pos _
  rw [lineRows,digits_length]
  simp only [l,List.map_map] at h
  exact h

variable [Nontrivial N.V]

abbrev indexedLines := fun j => (C.numbered j).1
abbrev lineKeys := fun j => (C.numbered j).2

variable (s : List C.activeSlots) (hs : Listing s)
    [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)

def spectralTable :=
  C.listedTable C.scalarBasis C.indexedLines s C.lineSlots hs C.lineSlots_spec C.lineKeys hd main

theorem spectral_count :
    (C.spectralTable s hs hd main).val.plan.chart.count = C.lineRows.length := rfl

theorem spectral_image (i k : Fin C.lineRows.length) (g : N.G) :
    (C.spectralTable s hs hd main).val.plan.chart.labels.toPerm g i = k ↔
      ∀ j : C.otherSlots, C.testLine j g⁻¹ (C.lineRows.get i j) (C.lineRows.get k j) = true := by
  let r : Fin C.lineRows.length := (C.spectralTable s hs hd main).val.plan.chart.labels.toPerm g i
  have eq (j : C.otherSlots) :
      C.testLine j g⁻¹ (C.lineRows.get i j) (C.lineRows.get k j) = true ↔
        C.lineRows.get r j = C.lineRows.get k j := by
    rw [testLine_spec]
    have hr := C.listed_action C.scalarBasis C.indexedLines s C.lineSlots hs C.lineSlots_spec
      C.lineKeys hd main i g⁻¹ j
    exact (congrArg (· = (C.numbered j).2 (C.lineRows.get k j)) hr.symm).to_iff.trans
      (C.numbered j).2.injective.eq_iff
  change r = k ↔ _
  simp_rw [eq]
  exact ((indices_listing C.lineCount C.lineSlots_spec).nodup.get_inj_iff.symm).trans funext_iff

end GI.Vector.Affine.Frame.Chief
