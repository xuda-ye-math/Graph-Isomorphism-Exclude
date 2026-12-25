module

public import GITheory.Position.Local
public import GITheory.Group.Simple.Subnormal
public import GITheory.Group.Simple.Alternating.Stabilizer

@[expose] public section

/-!
# An alternating mark sees the simple quotient in its natural degree

The minimal lift is already perfect. Its subnormal image in a symmetric
group is therefore alternating as soon as the image is nontrivial.
-/

noncomputable section

namespace GI.Position

variable {G H Y : Type*} [Group G] [Group H]

theorem subnormal_image (q : G →* H) (hr : q.range.IsSubnormal)
    {K : Subgroup G} (h : K.IsSubnormal) : (K.map q).IsSubnormal := by
  have hh := (h.map q.rangeRestrict_surjective).trans' hr
  rw [Subgroup.map_map] at hh
  exact hh

variable [Fintype Y] [DecidableEq Y]

theorem alt_image [Group.IsPerfect G] (hy : 5 ≤ Nat.card Y)
    (q : G →* Equiv.Perm Y) (hs : q.range.IsSubnormal) (ha : ∃ x, q x ≠ 1) :
    q.range = alternatingGroup Y := by
  have hle : q.range ≤ alternatingGroup Y := by
    have he := congrArg (Subgroup.map q) (Group.IsPerfect.commutator_eq_top (G := G))
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top] at he
    exact he.ge.trans ((Subgroup.commutator_mono le_top le_top).trans
      alternatingGroup.commutator_perm_le)
  rcases Alternating.subnormal_trichotomy hy q.range hs with hb | ht | ht
  · obtain ⟨x,hx⟩ := ha
    exact False.elim (hx (Subgroup.mem_bot.mp (hb ▸ (show q x ∈ q.range from ⟨x,rfl⟩))))
  · exact ht
  · exact le_antisymm hle (ht.symm ▸ le_top)

variable {T : Type*} [Group T] {p : G →* T}

theorem Lift.alt_equiv [Finite G] [IsSimpleGroup T] [Group.IsPerfect T]
    (L : Lift p) (hy : 5 ≤ Nat.card Y) (q : L.J →* Equiv.Perm Y)
    (hs : q.range.IsSubnormal) (ha : ∃ x, q x ≠ 1) :
    ∃ e : T ≃* alternatingGroup Y, ∀ x, (e (L.proj x)).val = q x := by
  have := L.perfect
  let b := MulEquiv.subgroupCongr (alt_image hy q hs ha)
  let := alternatingGroup.isSimpleGroup hy
  let := b.isSimpleGroup
  obtain ⟨f,hf,h,_⟩ := L.quotient q ha
  let a := MulEquiv.ofBijective f ⟨Simple.injective_of_surjective f hf,hf⟩
  refine ⟨a.symm.trans b, fun x => ?_⟩
  rw [← h x]
  change (b (a.symm (a (q.rangeRestrict x)))).val = _
  rw [a.symm_apply_apply]
  rfl

variable {S : Type*} [Group S] {B : Subgroup S} {r : B →* T}

namespace Observation

variable (O : Observation S) (L : Lift r) (h : O.reads L)

def liftMap (h : O.reads L) : L.J →* O.C :=
  (B.subtype.comp L.J.subtype).codRestrict O.C fun g => h.1 ⟨g.val,g.property,rfl⟩

theorem liftMap_range (h : O.reads L) :
    (O.liftMap L h).range = (L.J.map B.subtype).subgroupOf O.C := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val,y.property,rfl⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem alternating [Finite S] [IsSimpleGroup T] [Group.IsPerfect T]
    (hB : B.IsSubnormal) (h : O.reads L)
    (hy : 5 ≤ Nat.card Y) (q : O.C →* Equiv.Perm Y)
    (hq : alternatingGroup Y ≤ q.range) (hk : q.ker ≤ O.act.ker) :
    ∃ e : T ≃* alternatingGroup Y, ∀ x, (e (L.proj x)).val = q (O.liftMap L h x) := by
  apply L.alt_equiv hy (q.comp (O.liftMap L h))
  · rw [MonoidHom.range_comp, O.liftMap_range L h]
    have hn := Subgroup.Normal.of_commutator_le _ (alternatingGroup.commutator_perm_le.trans hq)
    exact subnormal_image q hn.isSubnormal (L.normal.isSubnormal.trans' hB).subgroupOf
  · by_contra! he
    apply h.2
    rintro _ ⟨x,hx,rfl⟩
    exact (O.mem_silent (O.liftMap L h ⟨x,hx⟩).property).mpr
      (MonoidHom.mem_ker.mp (hk (MonoidHom.mem_ker.mpr (he ⟨x,hx⟩))))

end Observation
end GI.Position
