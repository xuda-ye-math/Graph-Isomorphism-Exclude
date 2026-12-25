module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Domain

@[expose] public section

/-!
# Three graph lists in the aligned carrier

The same ordered graph construction gives the ambient generators,
the roots of the retained top and the diagonal denominator. Only
the two invisible subgroups have independent generators.
-/

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful Centers Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)

def pack (s : List (H × H)) := s.map (enter q Z C W hw)

theorem read_pack (s : List (H × H)) (hs : listGroup s ≤ pairs q Z) :
    (pack q Z C W hw s).map (read q Z) = s := by
  rw [pack,List.map_map]
  exact (List.map_congr_left (g := id) fun a ha =>
    read_enter q Z C W hw a (hs (subset_closure ha))).trans (List.map_id s)

theorem pack_eq (s : List (H × H)) (hs : listGroup s ≤ pairs q Z) :
    listGroup (pack q Z C W hw s) = (listGroup s).comap (read q Z) := by
  have he : (listGroup (pack q Z C W hw s)).map (read q Z) = listGroup s := by
    rw [← listGroup_map,read_pack q Z C W hw s hs]
  exact (comap_map_eq_self_of_injective (read_injective q Z) _).symm.trans
    (congrArg (fun A => A.comap (read q Z)) he)

def generators (B : List H) := pack q Z C W hw (Cover.graph B W)

def relations (N : List H) := pack q Z C W hw (Cover.graph N C.invisible)

def invisible := pack q Z C W hw (productGenerators C.invisible C.invisible)

theorem generators_length (B : List H) :
    (generators q Z C W hw B).length = B.length + W.length :=
  (List.length_map _).trans (Cover.graph_size _ _)

theorem relations_length (N : List H) :
    (relations q Z C W hw N).length = N.length + C.invisible.length :=
  (List.length_map _).trans (Cover.graph_size _ _)

theorem invisible_length :
    (invisible q Z C W hw).length = C.invisible.length + C.invisible.length := by
  simp only [invisible,pack,List.length_map,productGenerators,List.length_append]

include hw in
theorem ambient_graph (B : List H) :
    listGroup (Cover.graph B W) = (listGroup B).prod ⊤ ⊓ pairs q Z := by
  have he : listGroup W = ((QuotientGroup.mk' Z).comp q).ker := by
    rw [← MonoidHom.comap_ker,QuotientGroup.ker_mk',hw]
  exact Cover.graph_exact _ _ _ he

theorem generators_eq (B : List H) :
    listGroup (generators q Z C W hw B) = (listGroup B).comap
      ((MonoidHom.fst H H).comp (read q Z)) := by
  have he := ambient_graph q Z W hw B
  rw [generators,pack_eq q Z C W hw _ (he.le.trans inf_le_right),he]
  exact Subgroup.ext fun x => ⟨fun h => h.1.1,
    fun h => ⟨⟨h,mem_top _⟩,read_mem q Z x⟩⟩

theorem generated (B : List H) (hb : listGroup B = ⊤) :
    listGroup (generators q Z C W hw B) = ⊤ := by
  rw [generators_eq,hb,comap_top]

theorem pairs_le : equalPairs q q ≤ pairs q Z := by
  intro x h
  rw [mem_pairs,show q x.1 = q x.2 from h,mul_inv_cancel]
  exact one_mem _

variable (N : List H) (hi : listGroup C.invisible = q.ker)

include hi

theorem read_relations :
    (relations q Z C W hw N).map (read q Z) = Cover.graph N C.invisible := by
  apply read_pack
  rw [Cover.graph_exact q N C.invisible hi]
  exact inf_le_right.trans (pairs_le q Z)

theorem relations_eq :
    listGroup (relations q Z C W hw N) =
      (pairedSubgroup q (listGroup N) ⊤).comap (read q Z) := by
  have he := Cover.graph_exact q N C.invisible hi
  rw [relations,pack_eq q Z C W hw _ (he.le.trans (inf_le_right.trans (pairs_le q Z))),he]

theorem equality (hb : listGroup N = ⊤) :
    (listGroup (relations q Z C W hw N)).map (read q Z) = equalPairs q q := by
  rw [← listGroup_map,read_relations q Z C W hw N hi,
      Cover.graph_exact q N C.invisible hi,hb,pairedSubgroup,top_prod_top,top_inf_eq]

theorem relation_eq (hb : listGroup N = ⊤) :
    listGroup (relations q Z C W hw N) = (equalPairs q q).comap (read q Z) := by
  rw [relations_eq q Z C W hw N hi,hb,pairedSubgroup,top_prod_top,top_inf_eq]

theorem invisible_eq :
    listGroup (invisible q Z C W hw) = (q.ker.prod q.ker).comap (read q Z) := by
  have he : listGroup (productGenerators C.invisible C.invisible) = q.ker.prod q.ker := by
    rw [listGroup_product,hi]
  have hp : q.ker.prod q.ker ≤ pairs q Z :=
    le_trans (fun _ h => (MonoidHom.mem_ker.mp h.1).trans (MonoidHom.mem_ker.mp h.2).symm)
      (pairs_le q Z)
  rw [invisible,pack_eq q Z C W hw _ (he.le.trans hp),he]

end GI.Abelian.Preliminary.Paired
