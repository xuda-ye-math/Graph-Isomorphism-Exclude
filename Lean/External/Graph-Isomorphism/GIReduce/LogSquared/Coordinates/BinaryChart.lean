module

public import GIReduce.LogSquared.Coordinates.LinearChart
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Permutation matrices and the two sign coordinates in characteristic two
-/

namespace GI.LogSquared.Coordinates


namespace LinearChart
open GI.LogSquared.Models Equiv
open scoped MatrixGroups

variable {I : Type} [Fintype I] [DecidableEq I]

def binaryMatrix : Perm I →* GL I (ZMod 2) := Matrix.permMatrixHom.toHomUnits

theorem binary_injective : Function.Injective (binaryMatrix (I := I)) := by
  intro g h he
  have hm : (g⁻¹).permMatrix (ZMod 2) = (h⁻¹).permMatrix (ZMod 2) :=
    congrArg Units.val he
  apply inv_injective
  apply Perm.ext
  intro i
  let v : I → ZMod 2 := fun j => if j = g⁻¹ i then 1 else 0
  have hn := congrArg (fun A : Matrix I I (ZMod 2) => A.mulVec v i) hm
  rw [Matrix.permMatrix_mulVec,Matrix.permMatrix_mulVec] at hn
  by_contra hne
  simp [v] at hn
  exact hne hn.symm

variable {T : Type} [Group T] [DecidableEq T] {w : ℕ}

noncomputable def binary (s : CoverTable T) (f : T →* Perm I) (hf : Function.Injective f)
    (hw : Nat.card I = w) : LinearChart T w where
  F := ZMod 2
  I := I
  -- Native binary charts are light. The heavy frame solver never reads this list.
  vectors := ⟨Finset.univ.toList,fun _ => by simp,Finset.nodup_toList _⟩
  weight := by rw [hw,Nat.card_eq_fintype_card,ZMod.card,show Nat.clog 2 2 = 1 by decide,mul_one]
  G := T
  elements := s
  matrix := binaryMatrix.comp f
  faithful := binary_injective.comp hf
  project := MonoidHom.id T
  onto := Function.surjective_id
  scalar g hg := by
    have eq : g = 1 := hg
    rw [eq,map_one,Units.val_one]
    exact ⟨1,map_one _⟩

end LinearChart
end GI.LogSquared.Coordinates

