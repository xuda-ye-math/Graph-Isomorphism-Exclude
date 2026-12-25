module

public import GITheory.Bound.Linked.Assemble
public import GITheory.Group.Maps

@[expose] public section

/-!
# Reconstructing the entire solution coset

The lift assembled from row data can be nonlinear in its argument.
Lift each generator times the successful representative and take
the difference only afterwards. Then adjoin the exact source kernel.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X C : Type*} [Group G] [Group Q] (S : System G Q I X)
    (f : Operations G Q I) (l : List I) (k : Q → List G)

def delta (q y : Q) := S.assemble f l (y*q) * (S.assemble f l q)⁻¹

def restore (r : GeneratorCoset Q) : GeneratorCoset G :=
  ⟨r.generators.map (S.delta f l r.rep) ++ k r.rep,S.assemble f l r.rep⟩

variable {S f} {a b : X → C} (h : S.Correct a b f) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {r : GeneratorCoset Q} (hr : r.solutions = Matches S.rows (S.matrix a b))

include hr in
theorem rep_mem : r.rep ∈ Matches S.rows (S.matrix a b) :=
  hr ▸ (show r.rep ∈ r.solutions from mem_rightSet_self _ _)

include h hn hc hr in
theorem Correct.source_image : listGroup r.generators = (S.source a).map S.top := by
  have he := hr.trans (h.image l hn hc).symm
  rw [GeneratorCoset.solutions,S.source_coset a b (h.assemble_holds l (rep_mem hr) hn hc),
    project_coset] at he
  exact ((rightSet_eq_iff _ _ _ _).mp he).1

include h hn hc hr in
theorem Correct.delta_spec {y : Q} (hy : y ∈ r.generators) :
    S.delta f l r.rep y ∈ S.source a ∧ S.top (S.delta f l r.rep y) = y := by
  have hm : y*r.rep ∈ Matches S.rows (S.matrix a b) :=
    hr ▸ (show y*r.rep ∈ r.solutions from
      (mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure hy))
  constructor
  · rw [S.source_iff_mul _ _ (h.assemble_holds l (rep_mem hr) hn hc),delta,
      inv_mul_cancel_right]
    exact h.assemble_holds l hm hn hc
  rw [delta,map_mul,map_inv,h.assemble_top l hm,h.assemble_top l (rep_mem hr),mul_inv_cancel_right]

include h hn hc hr in
theorem Correct.restore_exact (hk : listGroup (k r.rep) = S.source a ⊓ S.top.ker) :
    (S.restore f l k r).solutions = S.solutions a b := by
  let s := r.generators.map (S.delta f l r.rep)
  have hs : listGroup s ≤ S.source a := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
    exact (h.delta_spec l hn hc hr hy).1
  have ht : s.map S.top = r.generators := by
    rw [show s = _ from rfl,List.map_map]
    exact (List.map_congr_left (g := id) (fun y hy =>
      (h.delta_spec l hn hc hr hy).2)).trans (List.map_id _)
  have he : (listGroup s).map S.top = (S.source a).map S.top := by
    rw [← listGroup_map,ht,h.source_image l hn hc hr]
  change RightSet (listGroup (s ++ k r.rep)) _ = _
  rw [listGroup_append,hk,generated_by_image_kernel S.top hs he]
  exact (S.source_coset _ _ (h.assemble_holds l (rep_mem hr) hn hc)).symm

theorem empty (he : Matches S.rows (S.matrix a b) = ∅) : S.solutions a b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  exact Set.notMem_empty _ (he ▸ S.top_solution a b hg)

end GI.Faithful.Linked.System
