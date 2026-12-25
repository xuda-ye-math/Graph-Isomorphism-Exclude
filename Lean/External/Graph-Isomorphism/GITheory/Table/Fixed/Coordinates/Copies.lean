module

public import GITheory.Table.Fixed.Coordinates.Bundle
public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Paired generators for every coordinate projection

The first projection consists of all conjugate copies of the chosen
factor, with the kernel adjoined. For the second projection each copy
contributes the identity except for the desired copy, which contributes
its original generators before conjugation.
-/

namespace GI.Tables.Fixed

variable {A M : Type} [Group A] [Group M] {n : ℕ} {T : Subgroup M}

structure Copies (q : A →* M) (z : Bundle M T n) where
  low : List A
  kernel : listGroup low = q.ker
  root : List A
  generates : (listGroup root).map q = T
  move : Fin n → A →* A
  compat : ∀ i g (hg : g ∈ listGroup root),
    q (move i g) = z.inc i ⟨q g,generates ▸ Subgroup.mem_map_of_mem q hg⟩

namespace Copies

variable {q : A →* M} {z : Bundle M T n} (d : Copies q z) (i : Fin n)

def pairs : List (A × A) :=
  ((List.finRange n).flatMap fun j =>
    d.root.map fun g => (d.move j g, if i = j then g else 1)) ++ d.low.map fun g => (g,1)

theorem length : (d.pairs i).length = n * d.root.length + d.low.length := by
  simp [pairs,List.length_flatMap]

theorem first : listGroup ((d.pairs i).map Prod.fst) = ⊤ := by
  let P := listGroup ((d.pairs i).map Prod.fst)
  have hk : q.ker ≤ P := by
    rw [← d.kernel]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact Subgroup.subset_closure (List.mem_map.mpr ⟨(g,1),
      List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩),rfl⟩)
  have hc (j : Fin n) : listGroup d.root ≤ P.comap (d.move j) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact Subgroup.subset_closure (List.mem_map.mpr ⟨_,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,
        List.mem_map.mpr ⟨g,hg,rfl⟩⟩),rfl⟩)
  have hs : P.map q = ⊤ := by
    apply z.span
    rintro j _ ⟨t,rfl⟩
    obtain ⟨g,hg,he⟩ := show t.val ∈ (listGroup d.root).map q by rw [d.generates]; exact t.property
    refine ⟨d.move j g,hc j hg,(d.compat j g hg).trans ?_⟩
    exact congrArg (z.inc j) (Subtype.ext he)
  exact (Subgroup.comap_map_eq_self hk).symm.trans (by rw [hs,Subgroup.comap_top])

variable [IsSimpleGroup T] [Group.IsPerfect T]

noncomputable def projection (q : A →* M) (z : Bundle M T n) (i : Fin n) : A →* M :=
  T.subtype.comp ((Pi.evalMonoidHom (fun _ : Fin n => T) i).comp (z.read.toMonoidHom.comp q))

theorem projection_eq (g : A) : projection q z i g = (z.read (q g) i).val := rfl

theorem ker_le : q.ker ≤ (projection q z i).ker := by
  intro g hg
  rw [MonoidHom.mem_ker,projection_eq,MonoidHom.mem_ker.mp hg,map_one]
  rfl

theorem respects : ∀ p ∈ d.pairs i, projection q z i p.1 = q p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    rw [projection_eq]
    simp only [d.compat j g (Subgroup.subset_closure hg),z.read_inc]
    by_cases hi : i = j
    · subst j
      rw [Pi.mulSingle_eq_same,ite_eq_left rfl]
    · rw [Pi.mulSingle_eq_of_ne hi,ite_eq_right hi,map_one]
      rfl
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    exact (MonoidHom.mem_ker.mp (ker_le i (d.kernel ▸ Subgroup.subset_closure hg))).trans
      (map_one q).symm

def both := d.pairs i ++ productGenerators d.low d.low

theorem both_generated : listGroup (d.both i) = equalPairs (projection q z i) q := by
  rw [both,listGroup_append,listGroup_product,d.kernel]
  exact equalPairs_generated _ _ _ _ (ker_le i) (d.respects i) (d.first i)

def swapped := (d.both i).map MulEquiv.prodComm.toMonoidHom

theorem swapped_generated : listGroup (d.swapped i) = equalPairs q (projection q z i) := by
  rw [swapped,listGroup_map,d.both_generated]
  ext p
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact (mem_equalPairs _ _ r |>.mp hr).symm
  · intro hp
    exact ⟨p.swap,(mem_equalPairs _ _ p |>.mp hp).symm,rfl⟩

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem swapped_length : (d.swapped i).length = n * d.root.length + 3 * d.low.length := by
  rw [swapped,List.length_map,both,List.length_append,d.length]
  simp only [productGenerators,List.length_append,List.length_map]
  omega

end Copies

end GI.Tables.Fixed
