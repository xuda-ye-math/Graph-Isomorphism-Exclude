module

public import GIReduce.Abelian.Types.Numbered

@[expose] public section

/-!
# Homogeneous children on the original permutation cover

The top kernel is carried by its original generators. The stabilizer is
computed by a Schreier pass on the label set, then compressed on the original
permutation domain. The component uses projected rows and the same probes.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable [DecidableEq P] (a : Labels N s)

abbrev labelsAction := GI.Abelian.Types.action N.action (listGroup s)

def rows : List N.G := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  exact N.domain.reduce (Sift.stabilizerList (labelsAction N s) a N.gens)

theorem rows_exact : listGroup (rows N s hs hn a) = stabilizer a := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  rw [rows,N.domain.reduce_eq,Sift.stabilizerList_correct,N.generated,top_inf_eq]

theorem rows_short : (rows N s hs hn a).length ≤ Fintype.card P ^ 2 :=
  N.domain.reduce_bound _

def generators := asMembers _ (rows N s hs hn a) (rows_exact N s hs hn a)

theorem generated : listGroup (generators N s hs hn a) = ⊤ := asMembers_generated _ _ _

theorem short : (generators N s hs hn a).length ≤ Fintype.card P ^ 2 := by
  rw [generators,asMembers,List.length_map,List.length_attach]
  exact rows_short N s hs hn a

omit [DecidableEq P] in
theorem bounded : GammaHat d (localAction a).left.range := by
  let τ := N.action.left.comp (stabilizer a).subtype
  have hτ : τ.range ≤ N.action.left.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  apply bounded_image τ _ (GammaHat.of_injective (Subgroup.inclusion hτ)
    (Subgroup.inclusion_injective _) N.bounded)
  intro g hg
  exact ((localAction a).left_eq_one g).mpr fun x =>
    Subtype.ext ((N.action.left_eq_one g.val).mp hg x.val)

def frame : Frame.{0,0} p P d where
  G := stabilizer a
  V := part a
  π := N.π.comap (stabilizer a).subtype
  faithful := fun _ _ he => Subtype.ext (N.faithful he)
  points := N.points
  full := N.full
  gens := generators N s hs hn a
  generated := generated N s hs hn a
  action := localAction a
  coords := N.partCoords a
  bounded := bounded N s a

theorem narrow : (frame N s hs hn a).width = N.width := by
  change max (N.partCoords a).gens.length (N.partCoords a).tests.length = _
  simp only [partCoords,List.length_map]
  rfl

theorem frame_pos : 0 < (frame N s hs hn a).dimension :=
  (frame N s hs hn a).dimension_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (part_nonzero a))

theorem frame_simple : (frame N s hs hn a).action.Simple := local_simple hs a

theorem frame_rank :
    (roster N s hs hn).length * (frame N s hs hn a).dimension ≤ N.dimension := by
  rw [Frame.dimension_eq,← count,Frame.dimension_eq]
  have := finite_index N.action (listGroup s)
  have h := N.action.part_index (normalized N.action (listGroup s)) a hs
  rw [LinearRight.index_of_transitive _ (N.action.labels_transitive
    (normalized N.action (listGroup s)) hs)] at h
  exact h

def kernelRows := (asMembers (listGroup s) s rfl).map (includeKernel a)

omit [DecidableEq P] in
theorem kernelRows_exact :
    listGroup (kernelRows N s a) = (topMap a).ker := by
  rw [kernelRows,listGroup_map,asMembers_generated,Subgroup.map_top]
  ext g
  rw [MonoidHom.mem_range,MonoidHom.mem_ker,topMap_kernel]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun hg => ⟨⟨g.val,hg⟩,Subtype.ext rfl⟩⟩

omit [DecidableEq P] in
theorem kernelRows_length : (kernelRows N s a).length = s.length := by
  rw [kernelRows,List.length_map,asMembers,List.length_map,List.length_attach]

end GI.Vector.Affine.Frame.Types
