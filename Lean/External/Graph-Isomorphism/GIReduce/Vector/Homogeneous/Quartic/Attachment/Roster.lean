module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Rows
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Chart
public import GIReduce.Vector.Homogeneous.Quartic.Projected.Number

@[expose] public section

/-!
# Generators and relations for the enlarged preliminary chart

Use the simultaneous image for the top and independent copies of the
base kernel for the rows. The probe computes the kernel on one copy.
These lists are made before any solution of the top table is known.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I] [AttachmentOrder I]

variable [DecidableEq I] [DecidableEq P] (o : I)

def allRows (I : Type) [Fintype I] [AttachmentOrder I] : List I :=
  AttachmentOrder.rows (I := I)

theorem allRows_complete (I : Type) [Fintype I] [AttachmentOrder I] (i : I) : i ∈ allRows I :=
  AttachmentOrder.complete i

theorem allRows_length (I : Type) [Fintype I] [AttachmentOrder I] : (allRows I).length = Fintype.card I :=
  AttachmentOrder.length

def baseRoots : List (A.baseTop S o).ker :=
  (asMembers _ (A.blockRoots S o) (A.blockRoots_exact S o)).map (A.baseKernel S o).toMonoidHom

theorem baseRoots_full : listGroup (A.baseRoots S o) = ⊤ := by
  rw [baseRoots,listGroup_map,asMembers_generated]
  exact Subgroup.map_top_of_surjective _ (A.baseKernel S o).surjective

theorem baseRoots_short : (A.baseRoots S o).length ≤ Fintype.card P ^ 2 := by
  rw [baseRoots,List.length_map,asMembers,List.length_map,List.length_attach]
  exact A.blockRoots_short S o

omit [AttachmentOrder I] [Fintype I] [DecidableEq I] [DecidableEq P] in
theorem probe_in_top : (A.jointCover S o).ker ≤ (A.blockTop S o).ker := by
  intro g hg
  rw [MonoidHom.mem_ker,A.block_reads,MonoidHom.mem_ker.mp hg,map_one]

def probeMap : (A.jointCover S o).ker →* (A.baseTop S o).ker :=
  (A.baseKernel S o).toMonoidHom.comp (Subgroup.inclusion (A.probe_in_top S o))

omit [DecidableEq I] [DecidableEq P] in
theorem probeMap_range : (A.probeMap S o).range = (A.baseProject S o).ker := by
  ext x
  rw [A.baseProject_ker]
  constructor
  · rintro ⟨g,rfl⟩
    exact g.property
  · obtain ⟨g,rfl⟩ := (A.baseKernel S o).surjective x
    exact fun hg => ⟨⟨g.val,hg⟩,rfl⟩

variable (r : List (A.fix S o)) (hr : listGroup r = (A.jointCover S o).ker)

def baseHidden : List (A.baseTop S o).ker := (asMembers _ r hr).map (A.probeMap S o)

omit [DecidableEq I] [DecidableEq P] in
theorem baseHidden_eq : listGroup (A.baseHidden S o r hr) = (A.baseProject S o).ker := by
  rw [baseHidden,listGroup_map,asMembers_generated,Subgroup.map_top,A.probeMap_range]

omit [DecidableEq I] [DecidableEq P] in
theorem baseHidden_length : (A.baseHidden S o r hr).length = r.length := by
  rw [baseHidden,List.length_map,asMembers,List.length_map,List.length_attach]

def baseView : A.syncBase S o →* Equiv.Perm (Fin w) :=
  (A.blockLocal S o).comp (A.baseValue S o)

variable (y : N.VectorPair)

omit [DecidableEq P] in
theorem baseView_supported : (A.baseFactors S o y).Supported (A.baseView S o) := by
  intro i x hx
  apply (A.baseProject_ker S o x).mpr
  apply MonoidHom.mem_ker.mp
  apply A.block_supported S o
  refine ⟨?_,hx⟩
  change A.blockTop S o (A.baseValue S o x.val) = 1
  rw [A.base_agrees,MonoidHom.mem_ker.mp x.property,map_one]

def syncGens :=
  N.gens.map (A.diagonal S o y) ++
    (A.baseRows S o y).insertAll (allRows I) fun _ => A.baseRoots S o

theorem syncGens_full : listGroup (A.syncGens S o y) = ⊤ := by
  let M := A.baseRows S o y
  have he : listGroup (M.insertAll (allRows I) (fun _ => A.baseRoots S o)) = M.outer.ker := by
    apply M.insert_eq _ (allRows_complete I) _ _ le_rfl
    exact fun _ => iff_of_true (MonoidHom.mem_ker.mpr rfl)
      (fun _ => (A.baseRoots_full S o).ge (Subgroup.mem_top _))
  rw [syncGens,listGroup_append,listGroup_map,N.generated,Subgroup.map_top,he,← top_inf_eq M.outer.ker]
  apply generated_by_image_kernel _ le_top
  apply le_antisymm (Subgroup.map_mono le_top)
  rintro _ ⟨z,_,rfl⟩
  obtain ⟨g,hg⟩ := (A.visible S).rangeRestrict_surjective (M.outer z)
  exact ⟨_,⟨g,rfl⟩,hg⟩

theorem syncGens_short : (A.syncGens S o y).length ≤
    N.gens.length + Fintype.card I * Fintype.card P ^ 2 := by
  rw [syncGens,List.length_append,List.length_map]
  have h := (A.baseRows S o y).insert_length (allRows I) (fun _ => A.baseRoots S o) _
    (fun _ => A.baseRoots_short S o)
  rw [allRows_length] at h
  exact Nat.add_le_add_left h _

def roster : (A.baseRows S o y).Roster where
  rows := allRows I
  complete := allRows_complete I
  roots := A.baseRoots S o
  generated := A.baseRoots_full S o
  hidden := A.baseHidden S o r hr
  gens := A.syncGens S o y
  full := A.syncGens_full S o y

theorem roster_hidden (i : I) : listGroup (A.roster S o r hr y).hidden =
    ((A.baseFactors S o y).project i).ker :=
  A.baseHidden_eq S o r hr

omit [DecidableEq P] in
theorem sync_class : GammaHat d (A.baseFactors S o y).Ambient := by
  let D := A.baseFactors S o y
  exact GammaHat.extension D.top (GammaHat.of_injective D.product.toMonoidHom D.product.injective
    (GammaHat.pi (A := A.fullFactors S o) fun _ => A.root_class.section_of
      (S.kernel_section A.topProjection o))) (A.projectClass S)


end GI.Vector.Homogeneous.Relative

