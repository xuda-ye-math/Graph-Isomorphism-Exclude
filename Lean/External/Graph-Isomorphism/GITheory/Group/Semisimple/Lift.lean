module

public import GITheory.Group.Semisimple.Components

@[expose] public section

/-!
# Lifting simple groups through a quotient

A minimal subgroup mapping onto a specified simple subgroup is perfect
when its image is perfect. Every nontrivial quotient of the lift still
maps onto the simple group. Two such lifts commute whenever their images
commute and the projection has central kernel.
-/

namespace GI.RadicalFree

variable {C Q S T : Type*} [Group C] [Group Q] [Group S] [Group T]

structure Lift (p : C →* Q) (f : T →* Q) where
  L : Subgroup C
  proj : L →* T
  onto : Function.Surjective proj
  agrees : ∀ x : L, p x.val = f (proj x)
  minimal : ∀ K : Subgroup L, K.map proj = ⊤ → K = ⊤

theorem exists_lift [Finite C] (p : C →* Q) (hp : Function.Surjective p)
    (f : T →* Q) (hf : Function.Injective f) : Nonempty (Lift p f) := by
  let X := {L : Subgroup C | L.map p = f.range}
  have hn : X.Nonempty := ⟨f.range.comap p,by
    change (f.range.comap p).map p = f.range
    rw [Subgroup.map_comap_eq,MonoidHom.range_eq_top.mpr hp,top_inf_eq]⟩
  obtain ⟨L,hl⟩ := (Set.toFinite X).exists_minimal hn
  have he : L.map p = f.range := hl.1
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  let d := (MulEquiv.subgroupCongr he).trans e.symm
  let q := d.toMonoidHom.comp (p.subgroupMap L)
  have ha (x : L) : p x.val = f (q x) :=
    congrArg (fun t : f.range => t.val)
      (e.apply_symm_apply (MulEquiv.subgroupCongr he (p.subgroupMap L x))).symm
  refine ⟨⟨L,q,d.surjective.comp (p.subgroupMap_surjective L),ha,?_⟩⟩
  intro K hk
  have hm : (K.map L.subtype).map p = f.range := by
    rw [Subgroup.map_map,show p.comp L.subtype = f.comp q from MonoidHom.ext ha,
      ← Subgroup.map_map,hk,Subgroup.map_top]
  apply Subgroup.map_injective L.subtype_injective
  rw [Subgroup.map_top,Subgroup.subtype_range]
  exact le_antisymm (Subgroup.map_subtype_le K) (hl.2 hm (Subgroup.map_subtype_le K))

namespace Lift

variable {p : C →* Q} {f : T →* Q} (D : Lift p f)

instance perfect [Group.IsPerfect T] : Group.IsPerfect D.L := by
  refine ⟨D.minimal _ ?_⟩
  rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top_of_surjective _ D.onto,
    ← commutator_def,Group.IsPerfect.commutator_eq_top]

theorem order [Finite C] [IsSimpleGroup T] (N : Subgroup D.L) [hn : N.Normal] (hne : N ≠ ⊤) :
    Nat.card T ≤ Nat.card (D.L ⧸ N) := by
  have hk := (hn.map D.proj D.onto).eq_bot_or_eq_top.resolve_right
    (fun ht => hne (D.minimal N ht))
  exact Nat.card_le_card_of_surjective _
    (QuotientGroup.lift_surjective_of_surjective N D.proj D.onto ((N.map_eq_bot_iff).mp hk))

open Subgroup

theorem commute [Group.IsPerfect T] {g : S →* Q} (D' : Lift p g)
    (hz : p.ker ≤ center C) (hc : ∀ x y, f x * g y = g y * f x) :
    D.L ≤ centralizer (D'.L : Set C) := by
  have hc' : D.L.map p ≤ centralizer (D'.L.map p : Set Q) := by
    rintro _ ⟨x,hx,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [D.agrees ⟨x,hx⟩,D'.agrees ⟨y,hy⟩]
    exact (hc _ _).symm
  have hk : ⁅D.L,D'.L⁆ ≤ p.ker := by
    rw [← Subgroup.map_eq_bot_iff,map_commutator,commutator_eq_bot_iff_le_centralizer]
    exact hc'
  have he : ⁅⁅D.L,D'.L⁆,D.L⁆ = ⊥ := by
    apply bot_unique
    exact (commutator_mono_right le_top).trans
      (commutator_top_right_eq_bot_iff_le_center.mpr (hk.trans hz)).le
  have he' : ⁅⁅D'.L,D.L⁆,D.L⁆ = ⊥ := by rw [commutator_comm D'.L D.L,he]
  have ht := commutator_commutator_eq_bot_of_rotate he he'
  rwa [commutator_eq_self,commutator_eq_bot_iff_le_centralizer] at ht

end Lift
end GI.RadicalFree
