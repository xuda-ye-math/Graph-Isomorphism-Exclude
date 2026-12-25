module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.SlotRows

@[expose] public section

/-!
# The ordered native slot list and its dimension

Every displayed prime-field matrix has a unique lift. The map back to
the original endomorphisms recovers the exact order, including repeated
and zero rows. Its rank also determines the slot dimension.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : Fin C.n)

theorem in_range (x : {T // T ∈ C.slotRows i}) :
    ∃ T ∈ (C.nativeMap i).range, T.restrictScalars (ZMod p) = x.val :=
  (C.slotRows_iff i x.val).mp (row_mem x.property)

def slotList := (C.slotRows i).attach.map fun x => (C.in_range i x).choose

theorem slotList_rows :
    (C.slotList i).map (LinearMap.restrictScalars (ZMod p)) = C.slotRows i := by
  unfold slotList
  rw [List.map_map]
  have h : (fun x : {T // T ∈ C.slotRows i} =>
      ((C.in_range i x).choose).restrictScalars (ZMod p)) = Subtype.val :=
    funext fun x => (C.in_range i x).choose_spec.2
  simp only [Function.comp_def,h,List.attach_map_subtype_val]

private theorem map_span {F V W : Type} [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] (f : V →ₗ[F] W) (l : List V) :
    (rowSpan F l).map f = rowSpan F (l.map f) := by
  rw [rowSpan,Submodule.map_span,rowSpan]
  congr 1
  ext z
  exact List.mem_map.symm

theorem slotList_span :
    rowSpan N.powerBase.K (C.slotList i) = (C.nativeMap i).range.toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (show y ∈ C.slotList i from hy)
    exact (C.in_range i x).choose_spec.1
  intro T ht
  let f := LinearMap.restrictScalarsₗ (ZMod p) N.powerBase.K N.V N.V (ZMod p)
  have hf : Function.Injective f := LinearMap.restrictScalars_injective (ZMod p)
  have h : f T ∈ (rowSpan (ZMod p) (C.slotList i)).map f := by
    rw [map_span]
    change _ ∈ rowSpan (ZMod p) ((C.slotList i).map (LinearMap.restrictScalars (ZMod p)))
    rw [C.slotList_rows,C.slotRows_iff]
    exact ⟨T,ht,rfl⟩
  obtain ⟨y,hy,he⟩ := h
  rw [← hf he]
  exact (Submodule.span_le_restrictScalars (ZMod p) N.powerBase.K _) hy

theorem slotRows_rank :
    finrank (ZMod p) (rowSpan (ZMod p) (C.slotRows i)) = N.scalarDegree * C.nativeDim i ^ 2 := by
  let f := LinearMap.restrictScalarsₗ (ZMod p) N.powerBase.K N.V N.V (ZMod p)
  let g := f.comp ((C.nativeMap i).toLinearMap.restrictScalars (ZMod p))
  have hg : Function.Injective g :=
    (show Function.Injective f from LinearMap.restrictScalars_injective (ZMod p)).comp
      (C.native_injective i)
  have he : rowSpan (ZMod p) (C.slotRows i) = g.range := by
    ext A
    rw [C.slotRows_iff]
    constructor
    · rintro ⟨T,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,rfl⟩
  rw [he,LinearMap.finrank_range_of_inj hg,← finrank_mul_finrank (ZMod p) N.powerBase.K,
    Module.finrank_linearMap,finrank_pi,Fintype.card_fin,finrank_eq_card_basis C.scalarBasis,
    Fintype.card_fin,sq]

end GI.Vector.Affine.Frame.Chief
