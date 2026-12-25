module

public import GIReduce.Table.Fixed.ImagePrice
public import GIReduce.Table.Fixed.Estimates.Minimal

@[expose] public section

/-!
# A single minimal normal subgroup in the faithful image

The quotient by the trivial subgroup preserves commutativity. Since the
image action is faithful and primitive, the first nontrivial layer already
has one parent. Its merge with the identity alignment gives the entire
matching set.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep

variable {H : Type} [Group H] {s d k n : ℕ}

structure First (x : ImageTask d k) where
  U : Subgroup x.P
  normal : U.Normal
  minimal : letI := normal; MinimalNormal U
  gens : List x.P
  generated : listGroup gens = U
  length : gens.length ≤ x.b ^ 2

attribute [instance] First.normal

namespace First

variable {x : ImageTask d k} (F : First x)

def factor : Factor x.b ⊥ F.U where
  lower := []
  upper := F.gens
  low := by simp [listGroup]
  high := F.generated
  lower_length := Nat.zero_le _
  upper_length := F.length
  chief := ⟨bot_lt_iff_ne_bot.mpr F.minimal.nontrivial, fun K hk _ hu => F.minimal.minimal K hk hu⟩

theorem abelian :
    IsMulCommutative (sectionGroup ⊥ F.U) ↔ IsMulCommutative F.U := by
  let q := QuotientGroup.mk' (⊥ : Subgroup x.P)
  have hq := q.ker_eq_bot_iff.mp (QuotientGroup.ker_mk' _)
  let e : F.U ≃* sectionGroup ⊥ F.U := MulEquiv.ofBijective (q.subgroupMap F.U)
    ⟨q.subgroupMap_injective _ hq, q.subgroupMap_surjective _⟩
  exact ⟨Pull.commutative e, Pull.commutative e.symm⟩

theorem transitive :
    ((RightAction.ofPerm x.P.subtype).comap F.U.subtype).Transitive := by
  apply x.primitive.normal_transitive _ _ F.minimal.nontrivial
  rw [RightAction.toPerm_ofPerm]
  exact x.P.subtype_injective

end First

namespace Task

variable (x : Task d k s H) (F : First x.image)

abbrev low := (⊥ : Subgroup x.action.toPerm.range).comap x.projection.project
abbrev high := F.U.comap x.projection.project

instance high_normal : (x.high F).Normal := F.normal.comap x.projection.project

theorem low_eq : x.low = x.action.toPerm.ker := x.action.toPerm.ker_rangeRestrict

def first : Factor s x.low (x.high F) := by
  have : (show Subgroup x.action.toPerm.range from F.U).Normal := F.normal
  exact x.projection.factor (B := ⊥) (U := F.U) F.factor

theorem first_abelian :
    IsMulCommutative (sectionGroup x.low (x.high F)) ↔ IsMulCommutative F.U :=
  (Pull.abelian x.projection.project x.projection.onto).trans F.abelian

theorem first_short (h : ¬ IsMulCommutative F.U) :
    Factor.ShortPower x.low (x.high F) x.N :=
  x.projection.short (K := ⊥) (U := F.U) (short_minimal x.image F.U F.minimal h)

theorem first_transitive : (x.action.comap (x.high F).subtype).Transitive := by
  intro i j
  obtain ⟨z, hz⟩ := F.transitive i j
  obtain ⟨g, hg⟩ := x.projection.onto z.val
  refine ⟨⟨g, show x.projection.project g ∈ F.U from hg.symm ▸ z.property⟩, ?_⟩
  have he := congrArg (fun p : x.image.P => p.val⁻¹ i) hg
  exact (x.action.inv_toPerm_apply g i).symm.trans (he.trans hz)

end Task

namespace OrbitLayer

variable {ρ : RightAction H (Fin n)} {U : Subgroup H} (p : OrbitLayer ρ U)
    (ht : (ρ.comap U.subtype).Transitive)

include ht in
theorem all_children (a : Fin p.count) (x : Fin n) : p.layer.parent x = a := by
  obtain ⟨g, he⟩ := ht (p.child a) x
  exact (p.child_iff a x).mpr ⟨g, g.property, he⟩

include ht in
theorem unique_parent (a b : Fin p.count) : a = b :=
  (p.child_parent a).symm.trans (p.all_children ht b _)

include ht in
theorem complete (T : Table H (Fin n)) (a : Fin p.count) (u : H) :
    p.layer.table T a (p.action.act a u) = Matches ρ T := by
  ext g
  rw [p.layer.table_iff, and_iff_right (p.unique_parent ht _ _)]
  exact ⟨fun h x => h x (p.all_children ht a x), fun h x _ => h x⟩

end OrbitLayer

end GI.Tables.Fixed
