module

public import GIReduce.LogSquared.Tables.Allowed

@[expose] public section

/-!
# Independent moves over a listed row group

Use a generator in a single coordinate for the kernel. For the outer
action take one difference of alignments for each admissible permutation.
No intersection is called while constructing these lists.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {G : Type} [Group G] {t : Grid G} (a : t.Assignment)
    (l : List (Perm t)) (W : Subgroup (Perm t)) (hc : Rectangle (entries t.cell))

def singles : List (Product t) :=
  (List.finRange t.rows).flatMap fun i =>
    (a.matched i).generators.map (Wreath.singleMap G _ i)

def gens : List (Product t) :=
  singles a ++ (allowed t l).map fun b => b.coset.rep * a.coset.rep⁻¹

theorem length {b : ℕ} (hb : ∀ i, (a.matched i).generators.length ≤ b) :
    (gens a l).length ≤ t.rows * b + l.length := by
  rw [gens,List.length_append,List.length_map]
  refine Nat.add_le_add ?_ (allowed_length t l)
  refine (Query.flatMap_length_le _ _ b ?_).trans (by rw [List.length_finRange])
  intro i _
  rw [List.length_map]
  exact hb i

theorem base_mem (w : Product t) (h : w ∈ (a.frame hc).independent) (he : w.outer = 1) :
    w ∈ listGroup (gens a l) := by
  have hb : w.base ∈ (listGroup (gens a l)).comap (Wreath.baseMap G (Fin t.rows)) := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have hi : listGroup (a.matched i).generators ≤
        (listGroup (gens a l)).comap (Wreath.singleMap G _ i) := by
      refine (Subgroup.closure_le _).mpr ?_
      intro z hz
      exact Subgroup.subset_closure (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨z,hz,rfl⟩⟩)))
    apply hi
    apply (a.link_self hc i _).mp
    simpa only [he,inv_one,Equiv.Perm.one_apply] using ((a.frame hc).independent_iff w).mp h i
  have e : w = Wreath.baseMap G (Fin t.rows) w.base := Wreath.ext rfl he
  exact e.symm ▸ (show Wreath.baseMap G (Fin t.rows) w.base ∈ listGroup (gens a l) from hb)

theorem shift_valid (b : t.Assignment) :
    ∀ i, b.coset.rep.base i ∈ entries t.cell i (b.coset.rep.outer⁻¹ i) := by
  intro i
  change (b.matched i).rep ∈ entries t.cell i ((b.σ⁻¹)⁻¹ i)
  rw [inv_inv,b.matched_solutions]
  exact mem_rightSet_self _ _

include hc in
theorem difference (b : t.Assignment) :
    b.coset.rep * a.coset.rep⁻¹ ∈ (a.frame hc).independent :=
  ((a.frame hc).rightSet_iff b.coset.rep).mpr (shift_valid b)

end GI.LogSquared.Star
