module

public import GIReduce.Vector.Affine.Principal.Branches

@[expose] public section

/-!
# Combining alternating letter sets

Keep an explicit numbering of the colors and their disjoint union.
A new rectangular family of slots can be prepended without changing
the product coordinates of earlier families.
-/

namespace GI.Vector.Affine

open GI.Position.Batches.Ordinary Equiv

structure Bundle where
  I : Type
  width : I → ℕ
  large : ∀ i, 5 ≤ width i
  colors : ℕ
  label : I ≃ Fin colors
  count : ℕ
  point : (Σ i, Fin (width i)) ≃ Fin count

namespace Bundle

variable (A B : Bundle)

abbrev Product := ∀ i, alternatingGroup (Fin (A.width i))

def rectangle (m n : ℕ) (hn : 5 ≤ n) : Bundle where
  I := Fin m
  width _ := n
  large _ := hn
  colors := m
  label := Equiv.refl _
  count := m*n
  point := (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv

def empty := rectangle 0 5 le_rfl

def sum : Bundle where
  I := A.I ⊕ B.I
  width := Sum.elim A.width B.width
  large i := by cases i with
    | inl i => exact A.large i
    | inr i => exact B.large i
  colors := A.colors+B.colors
  label := (Equiv.sumCongr A.label B.label).trans finSumFinEquiv
  count := A.count+B.count
  point := (Equiv.sumSigmaDistrib _).trans
    ((Equiv.sumCongr A.point B.point).trans finSumFinEquiv)

def split : (A.sum B).Product ≃* A.Product × B.Product where
  toEquiv := Equiv.sumPiEquivProdPi _
  map_mul' _ _ := rfl

def color (x : Fin A.count) := A.label (A.point.symm x).1

def sectionEquiv (i : A.I) : Fin (A.width i) ≃
    {z : (Σ j, Fin (A.width j)) // z.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun z := finCongr (congrArg A.width z.property) z.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    change j = i at h
    subst j
    rfl

def blockEquiv (i : A.I) : Fin (A.width i) ≃
    ↥(Finset.univ.filter fun x => A.color x = A.label i) :=
  (A.sectionEquiv i).trans (A.point.subtypeEquiv (fun z => by
    change z.1 = i ↔ A.point z ∈ Finset.filter (fun x => A.color x = A.label i) Finset.univ
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),color,A.point.symm_apply_apply,
      A.label.injective.eq_iff]))

def letters : Letters (Fin A.count) (Fin A.colors) where
  color := A.color
  large i := by
    obtain ⟨j,rfl⟩ := A.label.surjective i
    rw [← Fintype.card_coe,← Fintype.card_congr (A.blockEquiv j),Fintype.card_fin]
    exact A.large j

def relabel : A.letters.Product ≃* (∀ i : A.I, alternatingGroup (A.letters.block (A.label i))) where
  toEquiv := (Equiv.piCongrLeft (fun j => ↥(alternatingGroup (A.letters.block j))) A.label).symm
  map_mul' _ _ := rfl

def present : A.Product ≃* A.letters.Product :=
  (MulEquiv.piCongrRight fun i => (A.blockEquiv i).altCongrHom).trans A.relabel.symm

end Bundle
end GI.Vector.Affine
