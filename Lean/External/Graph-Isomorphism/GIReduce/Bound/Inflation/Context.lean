module

public import GIReduce.Bound.Inflation.Direct
public import GIReduce.Bound.Layers.Search
public import GIReduce.Table.Fixed.Estimates.Radical.Column

@[expose] public section

/-!
# A perfect chief factor on an arbitrary permutation cover

The permutation cover has degree s and may be outside Γ̂_d. We use
the degree s for the permutation search. The bound Γ̂_d enters only
on the quotient by the current denominator, so each simple factor
still embeds in Sym d.
-/

namespace GI.Faithful.Layer

open GI.ChiefStep GI.Tables.Fixed GI.Tables.Fixed.Joint

variable {d : ℕ} {J : TopBase d} {B U : Slice J}

structure PerfectStep (B U : Slice J) : Prop where
  above : J.cover.denominator ≤ B.group
  chief : ChiefStep B.group U.group
  perfect : Group.IsPerfect (B.factor U)

namespace PerfectStep

theorem of_minimal (hb : J.cover.denominator ≤ B.group) (h : B.group < U.group)
    (hp : Group.IsPerfect (B.factor U))
    (hm : let _ := section_normal (B := B.group) (U := U.group)
          MinimalNormal (B.factor U)) : PerfectStep B U := by
  refine ⟨hb,⟨h,?_⟩,hp⟩
  intro M hM hl hu
  let q := QuotientGroup.mk' B.group
  have he : (M.map q).comap q = M := by
    rw [Subgroup.comap_map_eq,show q.ker = B.group from QuotientGroup.ker_mk' _,
      sup_eq_left.mpr hl]
  rcases hm.minimal (M.map q) (hM.map q (QuotientGroup.mk'_surjective _))
      (Subgroup.map_mono hu) with hh|hh
  · left
    exact le_antisymm (((Subgroup.map_eq_bot_iff (f := q) M).mp hh).trans
      (QuotientGroup.ker_mk' _).le) hl
  right
  rw [← he,hh,Slice.factor,sectionGroup,Subgroup.comap_map_eq,QuotientGroup.ker_mk',
    sup_eq_left.mpr h.le]

variable (w : PerfectStep B U)

include w in
theorem nonabelian : ¬ IsMulCommutative (B.factor U) := by
  have := B.nontrivial U w.chief.strict
  have := w.perfect
  exact fun he => Group.IsPerfect.not_isSolvable (B.factor U) inferInstance

def cover (J : TopBase d) : Numbered J.degree J.degree J.cover.group where
  action := J.cover.group.subtype
  injective := J.cover.group.subtype_injective
  gens := (Slice.full J).gens
  generated := (Slice.full J).generated
  classBound := (GammaHat.perm (by simp)).subgroup _

def context : Section J.degree J.degree J.cover.group where
  base := cover J
  length := (Slice.full J).length
  n := 1
  B := B.group
  U := U.group
  factor := ⟨B.gens,U.gens,B.generated,U.generated,B.length,U.length,w.chief⟩
  nonabelian := w.nonabelian
  source := RightAction.ofPerm 1
  kernel := by
    rw [RightAction.toPerm_ofPerm]
    exact fun _ _ => MonoidHom.mem_ker.mpr rfl
  a := ⟨0,OrbitLayer.count_pos _ (by decide : 1 ≤ 1)⟩

include w in
theorem embeds {T : Type} [Group T] [IsSimpleGroup T] {b : ℕ}
    (e : B.factor U ≃* (Fin b → T)) (hb : 1 ≤ b) : EmbedsSym d T := by
  have hg : GammaHat d B.cover.denote := (B.enlarge w.above).classBound
  have hf := GammaHat.of_surjective e.toMonoidHom e.surjective (hg.subgroup (B.factor U))
  let i : Fin b := ⟨0,hb⟩
  exact (GammaHat.of_surjective (Pi.evalMonoidHom (fun _ : Fin b => T) i)
    (fun t => ⟨fun _ => t,rfl⟩) hf).simple

theorem embeds_seed (v : w.context.Seed) : EmbedsSym d v.T :=
  w.embeds v.split v.positive

end PerfectStep
end GI.Faithful.Layer
