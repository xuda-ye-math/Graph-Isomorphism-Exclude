module

public import GIReduce.Algebra.Finite.Selection.Kernels
public import GITheory.Algebra.Finite.Solvable.Characters

@[expose] public section

/-!
# Computing the center of a layer in the linear image

A tuple of commutator characters on the layer generators detects its
center modulo the unknown representation kernel. The characters are
evaluated directly in the operator algebra, and their kernels are
intersected by successive multiplicative preimages.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Solvable Subgroup
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    (N : Frame p P) (a d : List N.G)
    (hd : ⁅listGroup d,listGroup d⁆ ≤ listGroup a)
    (hc : listGroup a ≤ N.central (listGroup d))

def characters : List (listGroup d →* (N.algebra (listGroup a))ˣ) :=
  let φ := Solvable.scalarMap _ (N.image_mem (listGroup a))
  d.attach.map fun x => unitCharacter N.imageMap hd hc φ
    ⟨x.val,Subgroup.subset_closure x.property⟩

omit [DecidableEq P] in
theorem characters_length : (N.characters a d hd hc).length = d.length := by
  rw [characters,List.length_map,List.length_attach]

omit [DecidableEq P] in
theorem characters_iff (y : listGroup d) :
    (∀ χ ∈ N.characters a d hd hc, χ y = 1) ↔ y.val ∈ N.central (listGroup d) := by
  rw [characters,List.forall_mem_map,← N.centralTest_iff,centralTest,List.all_eq_true]
  simp only [List.mem_attach,true_implies,decide_eq_true_eq]
  constructor
  · intro h x hx
    exact (N.commute_iff y.val x).mp ((unitCharacter_iff _ hd hc _
      (Solvable.scalarMap_injective _ (N.image_mem _))
      ⟨x,Subgroup.subset_closure hx⟩ y).mp (h ⟨x,hx⟩))
  · intro h x
    exact (unitCharacter_iff _ hd hc _ (Solvable.scalarMap_injective _ (N.image_mem _))
      _ _).mpr ((N.commute_iff y.val x.val).mpr (h x.val x.property))

variable [IsMulCommutative (N.algebra (listGroup a))]

def centerList : List N.G :=
  let _ := (N.algebraData a).decEq
  let t : List (listGroup d) := (N.restrict d).kernels (N.characters a d hd hc)
  t.map (listGroup d).subtype

theorem centerList_length :
    (N.centerList a d hd hc).length ≤ Nat.card P * Nat.card P := by
  let _ := (N.algebraData a).decEq
  let t : List (listGroup d) := (N.restrict d).kernels (N.characters a d hd hc)
  change (t.map (listGroup d).subtype).length ≤ _
  rw [List.length_map]
  exact (N.restrict d).kernels_length (N.characters a d hd hc)

theorem centerList_eq [IsDomain (N.algebra (listGroup a))] :
    listGroup (N.centerList a d hd hc) = listGroup d ⊓ N.central (listGroup d) := by
  have := N.finite_algebra (listGroup a)
  let _ := (N.algebraData a).decEq
  let t : List (listGroup d) := (N.restrict d).kernels (N.characters a d hd hc)
  have he (y : listGroup d) : y ∈ listGroup t ↔ y.val ∈ N.central (listGroup d) :=
    ((N.restrict d).kernels_iff (N.characters a d hd hc) y).trans (N.characters_iff a d hd hc y)
  change listGroup (t.map (listGroup d).subtype) = _
  rw [listGroup_map]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,(he y).mp hy⟩
  · rintro ⟨hx,hz⟩
    exact ⟨⟨x,hx⟩,(he _).mpr hz,rfl⟩

end GI.FiniteAlgebra.Dispatch.Frame
