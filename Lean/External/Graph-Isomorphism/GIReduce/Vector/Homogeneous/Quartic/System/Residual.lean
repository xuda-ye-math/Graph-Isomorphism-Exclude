module

public import GIReduce.Vector.Homogeneous.Quartic.System.Lifted
public import GIReduce.Vector.Homogeneous.Quartic.System.Local

@[expose] public section

/-!
# The complete local test from two short preimage lists

The center and the centralizer of the class-two core are represented
in the original permutation cover. Compute the residual socle in their
quotient, lift its derived group, and run the two homogeneity tests.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Service GI.Quartic GI.Vector.Homogeneous.Split.Atoms Subgroup

variable {p d u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)
    {D E : Subgroup A.top.ker} [D.Normal] (h : RelativeCore A.top.ker D E)
    (s : List N.G) (hs : listGroup s = (D.map A.top.ker.subtype).comap A.denote)
    (t : List N.G) (ht : listGroup t =
      ((centralizer (E : Set A.top.ker)).map A.top.ker.subtype).comap A.denote)

namespace CoreRows

abbrev C (E : Subgroup A.top.ker) := centralizer (E : Set A.top.ker)
abbrev H (E : Subgroup A.top.ker) := ((C A E).map A.top.ker.subtype).comap A.denote

def read (E : Subgroup A.top.ker) : H A E →* C A E where
  toFun x := ⟨⟨A.denote x.val,map_subtype_le (C A E) x.property⟩,by
    obtain ⟨y,hy,he⟩ := x.property
    exact (show y = ⟨A.denote x.val,map_subtype_le (C A E) x.property⟩ from
      Subtype.ext he) ▸ hy⟩
  map_one' := Subtype.ext (Subtype.ext (map_one A.denote))
  map_mul' x y := Subtype.ext (Subtype.ext (map_mul A.denote x.val y.val))

theorem onto : Function.Surjective (read A E) := by
  intro y
  obtain ⟨x,hx⟩ := A.onto y.val.val
  exact ⟨⟨x,⟨y.val,y.property,hx.symm⟩⟩,Subtype.ext (Subtype.ext hx)⟩

def project (D E : Subgroup A.top.ker) [D.Normal] :=
  (QuotientGroup.mk' (D.subgroupOf (C A E))).comp (read A E)

theorem surjective : Function.Surjective (project A D E) :=
  (QuotientGroup.mk'_surjective _).comp (onto A)

theorem kernel : (project A D E).ker =
    ((D.map A.top.ker.subtype).comap A.denote).subgroupOf (H A E) := by
  ext x
  rw [MonoidHom.mem_ker,project,MonoidHom.comp_apply,QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff,mem_subgroupOf]
  constructor
  · intro hx
    exact ⟨(read A E x).val,hx,rfl⟩
  rintro ⟨y,hy,he⟩
  exact (show y = (read A E x).val from Subtype.ext he) ▸ hy

include h hs in
omit [D.Normal] in
theorem subset : listGroup s ≤ H A E :=
  hs.le.trans (comap_mono (map_mono h.central))

theorem bounded : GammaHat d (Linear.Core.residual D E) :=
  GammaHat.of_surjective _ (QuotientGroup.mk'_surjective _) (A.root_class.subgroup (C A E))

variable [DecidableEq P]

def rows : List (H A E) :=
  let k := liftList (H A E) s (subset A h s hs)
  have hk : listGroup k = (project A D E).ker := by
    rw [kernel,← hs]
    exact liftList_eq _ _ _
  liftedRows (N.domain.restrict (H A E)) (project A D E) (surjective A)
    (fullList _ t ht) (fullList_eq _ _ _) k hk h.radicalFree (bounded A)

theorem rows_bound : (rows A h s hs t ht).length ≤ Fintype.card P ^ 2 := by
  unfold rows
  exact liftedRows_bound _ _ _ _ _ _ _ _ _

theorem rows_eq : listGroup (rows A h s hs t ht) = liftedSocle (project A D E) := by
  unfold rows
  exact liftedRows_eq _ _ _ _ _ _ _ _ _

end CoreRows

open CoreRows

variable [DecidableEq P]

def residualRows := (rows A h s hs t ht).map (H A E).subtype

theorem residualRows_bound :
    (A.residualRows h s hs t ht).length ≤ Fintype.card P ^ 2 := by
  rw [residualRows,List.length_map]
  exact rows_bound A h s hs t ht

theorem residualRows_eq :
    (listGroup (A.residualRows h s hs t ht)).map A.denote =
      (residualTest D E).map A.top.ker.subtype := by
  have he : A.denote.comp (H A E).subtype =
      (A.top.ker.subtype.comp (C A E).subtype).comp (read A E) := rfl
  rw [residualRows,listGroup_map,rows_eq,Subgroup.map_map,he,← Subgroup.map_map,
    project,liftedSocle_map _ (CoreRows.onto A)]
  exact (Subgroup.map_map _ _ _).symm

def prepareCore : A.PreparedTest :=
  A.coreTest h s hs (A.residualRows h s hs t ht) (A.residualRows_eq h s hs t ht)

end GI.Vector.Homogeneous.Relative
