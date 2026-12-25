module

public import GITheory.Auxiliary.SingleExponential.Forest.FiberStep

@[expose] public section

/-!
# Supported values in the index kernel

If the two pointwise stabilizers generate the whole group, their
commutators with the index kernel show that the two corresponding local
kernels span its derived subgroup. Perfection of a single projection
makes the projection of the other kernel surjective. Intersecting these
normal kernels then realizes one coordinate at a time.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Fibers

open Equiv
open scoped commutatorElement

variable {X I : Type} [Fintype I] [DecidableEq I]
  {H : Subgroup (Perm X)} (B : Fibers H I)

theorem mem_coord_ker {i : I} {g : B.p.ker} :
    g ∈ (B.coord i).ker ↔ g.val ∈ B.pointwise i := by
  rw [MonoidHom.mem_ker,B.mem_pointwise]
  refine ⟨fun he x hx => ?_,fun h => Perm.ext fun x => Subtype.ext (h x.val x.property)⟩
  exact congrArg (fun f : Perm (B.block i) => (f ⟨x,hx⟩).val) he

theorem commutator_pointwise (i : I) :
    ⁅B.pointwise i, B.p.ker⁆ ≤ (B.coord i).ker.map B.p.ker.subtype := by
  apply Subgroup.commutator_le.mpr
  intro g hg k hk
  have hm : ⁅g,k⁆ ∈ B.p.ker := Subgroup.commutator_le_right _ _
    (Subgroup.commutator_mem_commutator hg hk)
  refine ⟨⟨_,hm⟩,B.mem_coord_ker.mpr ?_,rfl⟩
  have hc := B.conjugate_pointwise k ((B.pointwise i).inv_mem hg)
  rw [MonoidHom.mem_ker.mp hk] at hc
  change g*k*g⁻¹*k⁻¹ ∈ B.pointwise i
  rw [mul_assoc,mul_assoc,← mul_assoc k]
  exact (B.pointwise i).mul_mem hg hc

theorem pair_derived (he : B.next = ⊤) {i j : I} (hij : i ≠ j) :
    commutator B.p.ker ≤ (B.coord i).ker ⊔ (B.coord j).ker := by
  apply (Subgroup.map_le_map_iff_of_injective B.p.ker.subtype_injective).mp
  rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,Subgroup.subtype_range,
    Subgroup.map_sup]
  refine (Subgroup.commutator_mono_left (show B.p.ker ≤ (⊤ : Subgroup H) from le_top)).trans ?_
  rw [← he,B.pair hij,Subgroup.commutator_sup_right]
  exact sup_le_sup (B.commutator_pointwise i) (B.commutator_pointwise j)

theorem other_onto (he : B.next = ⊤) {i j : I} (hij : i ≠ j)
    [Group.IsPerfect (B.coord i).range] :
    (B.coord j).ker.map (B.coord i).rangeRestrict = ⊤ := by
  have h := Subgroup.map_mono (f := (B.coord i).rangeRestrict) (B.pair_derived he hij)
  rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top_of_surjective _
    (B.coord i).rangeRestrict_surjective,← commutator_def,Group.IsPerfect.commutator_eq_top,
    Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr (B.coord i).ker_rangeRestrict.ge,
    bot_sup_eq] at h
  exact top_unique h

theorem single (he : B.next = ⊤) (i : I) [Group.IsPerfect (B.coord i).range]
    (z : (B.coord i).range) :
    ∃ k : B.p.ker, (B.coord i).rangeRestrict k = z ∧
      ∀ j, i ≠ j → k.val ∈ B.pointwise j := by
  let s := {j | i ≠ j}
  have ht := Simple.normal_images _ (B.coord i).rangeRestrict_surjective
    (fun j => (B.coord j).ker) s (Set.toFinite _)
    (fun _ _ => inferInstance) (fun _ hj => B.other_onto he hj)
  obtain ⟨k,hk,hz⟩ := (show z ∈ (⨅ j ∈ s, (B.coord j).ker).map (B.coord i).rangeRestrict
    from ht.symm ▸ Subgroup.mem_top z)
  exact ⟨k,hz,fun j hj => B.mem_coord_ker.mp (Subgroup.mem_iInf.mp
    (Subgroup.mem_iInf.mp hk j) hj)⟩

end GI.Auxiliary.SingleExponential.Forest.Fibers
