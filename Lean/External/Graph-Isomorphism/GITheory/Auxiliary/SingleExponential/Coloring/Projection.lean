module

public import GITheory.Auxiliary.SingleExponential.Coloring.Small
public import GITheory.Position.Alternating

@[expose] public section

/-!
# The remaining projections

After the small blocks have been fixed pointwise, each moving projection
is subnormal in a symmetric group of large degree. It therefore contains
the alternating group. The orbit comparison transfers to each such block.
-/

namespace GI.Auxiliary.SingleExponential.Coloring.Towers

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [DecidableEq X]
  {J K : Subgroup (Perm X)} {b : Finset (Finset X)} (T : Towers J b)

theorem fixes (s : b) (g : T.remaining) : Stable g.val s.val :=
  (T.mem_kernel.mp (T.remaining_le g.property)).2 s

def projection (s : b) := restrictPerm T.remaining.subtype s.val (T.fixes s)

@[simp] theorem projection_apply (s : b) (g : T.remaining) (x : s.val) :
    (T.projection s g x).val = g.val x.val := rfl

abbrev Active := {s : b // (T.projection s).range ≠ ⊥}

theorem major (s : T.Active) : Major J s.val.val := by
  by_contra hn
  refine s.property (bot_unique ?_)
  rintro _ ⟨g,rfl⟩
  exact Subgroup.mem_bot.mpr (Perm.ext fun x =>
    Subtype.ext (g.property.2 s.val hn x.val x.property))

theorem active_size (s : T.Active) : 1024 ≤ Nat.card s.val.val := by
  rw [Nat.card_eq_fintype_card]
  exact (T.major s).1

theorem subnormal (s : T.Active) : (T.projection s.val).range.IsSubnormal := by
  let L := Primitive.setwise J s.val.val
  have hle : T.kernel ≤ L := fun g hg =>
    ⟨T.kernel_le hg,fun x => ((T.mem_kernel.mp hg).2 s.val x).symm⟩
  have hk : (T.kernel.subgroupOf L).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mpr
      ((show L ≤ J from fun _ h => h.1).trans
        ((Subgroup.normal_subgroupOf_iff_le_normalizer T.kernel_le).mp T.kernel_normal))
  have hn : (T.remaining.subgroupOf L).IsSubnormal := by
    refine .step _ _ (fun _ h => T.remaining_le h) hk.isSubnormal ⟨?_⟩
    intro g hg k
    exact T.remaining_normal.conj_mem (⟨g.val.val,g.property⟩ : T.kernel)
      hg (⟨k.val.val,k.property⟩ : T.kernel)
  let u := Primitive.restrict J (s.val.val : Set X)
  have hr : u.range.Normal := Subgroup.Normal.of_commutator_le _
    (alternatingGroup.commutator_perm_le.trans (T.major s).2)
  have he : (T.remaining.subgroupOf L).map u = (T.projection s.val).range := by
    ext g
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨⟨k.val,hk⟩,rfl⟩
    rintro ⟨k,rfl⟩
    exact ⟨⟨k.val,hle (T.remaining_le k.property)⟩,k.property,rfl⟩
  rw [← he]
  exact Position.subnormal_image u hr.isSubnormal hn

theorem full (s : T.Active) : alternatingGroup s.val.val ≤ (T.projection s.val).range := by
  rcases Alternating.subnormal_trichotomy ((show 5 ≤ 1024 by decide).trans (T.active_size s))
    _ (T.subnormal s) with he|he|he
  · exact False.elim (s.property he)
  · exact he.ge
  exact he.ge.trans' le_top

variable [Fintype X]

theorem projected (hK : K ≤ T.remaining) (h : Simulates T.remaining K (200*Fintype.card X))
    (s : T.Active) :
    alternatingGroup s.val.val ≤
      ((T.projection s.val).comp (Subgroup.inclusion hK)).range := by
  let a := T.projection s.val
  let u := a.comp (Subgroup.inclusion hK)
  have hm : Simulates a.range u.range (198*Fintype.card s.val.val) := by
    let e : s.val.val ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
    rintro c hc _ ⟨g,rfl⟩
    obtain ⟨k,hk,hs⟩ := h (transfer e c) (by
      rw [transfer_cost]
      have := Fintype.card_le_of_injective e e.injective
      omega) g.val g.property
    let l : K := ⟨k,hk⟩
    refine ⟨u l,⟨l,rfl⟩,?_⟩
    exact transfer_le hs (fun _ => rfl)
  refine hm.alternating ?_ le_rfl ((by decide : 4 ≤ 1024).trans (T.active_size s)) (T.full s)
  rintro _ ⟨k,rfl⟩
  exact ⟨Subgroup.inclusion hK k,rfl⟩

end GI.Auxiliary.SingleExponential.Coloring.Towers
