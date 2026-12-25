module

public import GITheory.Auxiliary.SingleExponential.Forest.FiberBase

@[expose] public section

/-!
# Realizing each fiber inside a normal subgroup

A normal subgroup moving the indices transitively contains a commutator
matching any desired value at one index. Its intersection with the other
coordinate kernels realizes that value while fixing every other fiber.
The construction works in particular for the pointwise stabilizer of
all the outside letters.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Fibers

open Equiv
open scoped commutatorElement

variable {X I : Type} [Fintype I] [DecidableEq I]
  {H : Subgroup (Perm X)} (B : Fibers H I)
  (he : B.next = ⊤) {N : Subgroup H} [N.Normal] (hn : N.map B.p = ⊤)

omit [N.Normal] in
include hn in
theorem move_in (i j : I) : ∃ g ∈ N, (B.p g).val i = j := by
  obtain ⟨a,ha⟩ := alternating_transitive B.small i j
  obtain ⟨g,hg,rfl⟩ := (show a ∈ N.map B.p from hn.symm ▸ Subgroup.mem_top a)
  exact ⟨g,hg,ha⟩

include he hn in
theorem normal_coord (i : I) [Group.IsPerfect (B.coord i).range] :
    (N.subgroupOf B.p.ker).map (B.coord i).rangeRestrict = ⊤ := by
  have := B.large
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨g,hg,hgi⟩ := B.move_in hn j i
  apply top_unique
  intro z _
  obtain ⟨k,hk,hz⟩ := (show z ∈ (B.coord j).ker.map (B.coord i).rangeRestrict from
    (B.other_onto he hj.symm).symm ▸ Subgroup.mem_top z)
  have hc : ⁅k.val,g⁆ ∈ B.p.ker := Subgroup.commutator_le_left _ _
    (Subgroup.commutator_mem_commutator k.property hg)
  have hd : ⁅k.val,g⁆ ∈ N := Subgroup.commutator_le_right _ _
    (Subgroup.commutator_mem_commutator k.property hg)
  let t : B.p.ker := ⟨g*k.val⁻¹*g⁻¹,Subgroup.Normal.conj_mem _
    (B.p.ker.inv_mem k.property) g⟩
  have ht : t ∈ (B.coord i).ker := B.mem_coord_ker.mpr
    (hgi ▸ B.conjugate_pointwise g ((B.pointwise j).inv_mem (B.mem_coord_ker.mp hk)))
  let u : B.p.ker := ⟨_,hc⟩
  have hu : u = k*t := Subtype.ext (by
    change k.val*g*k.val⁻¹*g⁻¹ = k.val*(g*k.val⁻¹*g⁻¹)
    group)
  refine ⟨u,hd,?_⟩
  rw [hu,map_mul,hz,show (B.coord i).rangeRestrict t = 1 from Subtype.ext
    (MonoidHom.mem_ker.mp ht),mul_one]

include he hn in
theorem normal_single (i : I) [Group.IsPerfect (B.coord i).range]
    (z : (B.coord i).range) : ∃ k : B.p.ker, k.val ∈ N ∧ (B.coord i).rangeRestrict k = z ∧
      ∀ j, i ≠ j → k.val ∈ B.pointwise j := by
  let s := {j | i ≠ j}
  let M := ⨅ j ∈ s, (B.coord j).ker
  have : M.Normal := Subgroup.normal_iInf_normal fun _ =>
    Subgroup.normal_iInf_normal fun _ => inferInstance
  have ht := Simple.normal_images _ (B.coord i).rangeRestrict_surjective
    (fun j => (B.coord j).ker) s (Set.toFinite _)
    (fun _ _ => inferInstance) (fun _ hj => B.other_onto he hj)
  have hf := Simple.map_inf _ _ M (B.normal_coord he hn i) ht
  obtain ⟨k,⟨hk,hl⟩,hz⟩ := (show z ∈ ((N.subgroupOf B.p.ker) ⊓ M).map
    (B.coord i).rangeRestrict from hf.symm ▸ Subgroup.mem_top z)
  exact ⟨k,hk,hz,fun j hj => B.mem_coord_ker.mp (Subgroup.mem_iInf.mp
    (Subgroup.mem_iInf.mp hl j) hj)⟩

include he hn in
theorem realize [∀ i, Group.IsPerfect (B.coord i).range]
    (z : ∀ i, (B.coord i).range) (s : Finset I) :
    ∃ k : B.p.ker, k.val ∈ N ∧ ∀ i ∈ s, (B.coord i).rangeRestrict k = z i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,N.one_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk,hz⟩ := ih
    obtain ⟨u,hu,he',ht⟩ := B.normal_single he hn i (((B.coord i).rangeRestrict k)⁻¹ * z i)
    refine ⟨k*u,N.mul_mem hk hu,?_⟩
    intro j hj
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [he',mul_inv_cancel_left]
    have hv := B.mem_coord_ker.mpr (ht j (fun e => hi (e.symm ▸ hj)))
    rw [hz _ hj,show (B.coord j).rangeRestrict u = 1 from Subtype.ext
      (MonoidHom.mem_ker.mp hv),mul_one]

end GI.Auxiliary.SingleExponential.Forest.Fibers
