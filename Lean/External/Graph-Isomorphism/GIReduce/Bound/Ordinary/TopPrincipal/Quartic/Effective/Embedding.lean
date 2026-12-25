module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Split

@[expose] public section

/-!
# Spectral projectors in a faithful ambient representation

A slot algebra acts with multiplicity in the ambient fourth power.
Passing to an injective image and independently rescaling the operators
by nonzero constants leaves the product factors in bijection. The
ordered row program is run on the ambient matrices themselves.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra

variable {F R U I : Type} [Field F] [Fintype R] [DecidableEq R]
    [Fintype U] [DecidableEq U] (M : I → Matrix R R F) (B : I → Matrix U U F)

structure Embedding where
  map : Matrix R R F →ₐ[F] Matrix U U F
  injective : Function.Injective map
  scalar : I → Fˣ
  eq : ∀ i, B i = (scalar i : F) • map (M i)

namespace Embedding

variable {M B} (D : Embedding M B)

theorem image : (algebra M).map D.map = algebra B := by
  unfold algebra
  rw [AlgHom.map_adjoin]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    have h := (algebra B).toSubmodule.smul_mem (↑(D.scalar i)⁻¹ : F) (item B i).property
    change (↑(D.scalar i)⁻¹ : F) • B i ∈ (algebra B).toSubmodule at h
    rw [D.eq,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at h
    exact h
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    rw [D.eq]
    apply Submodule.smul_mem (Algebra.adjoin F _).toSubmodule
    exact Algebra.subset_adjoin ⟨M i,⟨i,rfl⟩,rfl⟩

def transfer : algebra M ≃ₐ[F] algebra B :=
  ((algebra M).equivMapOfInjective D.map D.injective).trans
    (Subalgebra.equivOfEq _ _ D.image)

theorem transfer_item (i : I) :
    item B i = (D.scalar i : F) • D.transfer (item M i) :=
  Subtype.ext (D.eq i)

include D in
theorem commute (h : (Set.range M).Pairwise Commute) :
    (Set.range B).Pairwise Commute := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  have hc : Commute (M i) (M j) := by
    by_cases e : M i = M j
    · rw [e]
    · exact h ⟨_,rfl⟩ ⟨_,rfl⟩ e
  rw [D.eq,D.eq,Commute,SemiconjBy,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    mul_smul_comm,smul_comm, (hc.map D.map).eq]

include D in
theorem span {xs : List I} (h : rowSpan F (xs.map (item M)) = ⊤) :
    rowSpan F (xs.map (item B)) = ⊤ := by
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨x,rfl⟩ := D.transfer.surjective y
  have hx : x ∈ rowSpan F (xs.map (item M)) := by rw [h]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hB : item B i ∈ rowSpan F (xs.map (item B)) := row_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have hh := (rowSpan F (xs.map (item B))).smul_mem (↑(D.scalar i)⁻¹ : F) hB
    rwa [D.transfer_item,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at hh
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

variable {J : Type} [DecidableEq J] [Finite F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (u : Coordinates (ZMod p) F)
    (e : (J → F) ≃ₐ[F] algebra M)
    (xs : List I) (rs : List U) (hr : Listing rs)
    (hs : rowSpan F (xs.map (item M)) = ⊤)
    (hc : (Set.range M).Pairwise Commute)

theorem ambient :
    let q := split B xs rs hr (D.span hs) u (D.commute hc)
    let ans := q.run RowProgram.service
    ans.Nodup ∧
    (∀ A, A ∈ ans ↔ ∃ j, A = D.map (e (Pi.single j 1)).val) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (xs.length * u.gens.length) (rs.length ^ 2 * u.tests.length) :=
  split_product B xs rs hr (D.span hs) u (D.commute hc) (e.trans D.transfer)

end Embedding
end GI.Vector.Coordinates.Decompose.Effective.Spectrum
