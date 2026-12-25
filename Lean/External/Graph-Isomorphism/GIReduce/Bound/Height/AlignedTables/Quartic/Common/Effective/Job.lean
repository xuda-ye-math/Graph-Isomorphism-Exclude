module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Ready
public import GIReduce.Table.Fixed.Projection

@[expose] public section

/-!
# Data exposed by an arbitrary common trial

A trial is attached to an actual row source. The subgroup, two cosets,
and all row actions have short presentations even if the preceding
replies are incorrect. The residual lists are ordinary permutations on
the original marked points, with no quotient elements in the encoding.
-/

namespace GI.Faithful.Linked.CommonData

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame Function

structure Job where
  d : ℕ
  j : Internal d
  F : Frame j
  x : F.RowSource
  C : (x.presented true).Common
  T : C.presented.Cuts
  U : GeneratorCoset C.group
  V : GeneratorCoset C.group
  common_length :
    C.generators.length ≤ ((F.degree + F.markCount true) + (F.degree + F.markCount true))^2
  first_length : U.generators.length ≤ (F.degree + F.markCount true)^2
  second_length : V.generators.length ≤ (F.degree + F.markCount true)^2

namespace Job

variable (J : Job)

abbrev s := J.F.degree
noncomputable abbrev n := J.F.markCount true
noncomputable abbrev k := (J.x.layer true).count
noncomputable abbrev width := J.s + J.n
noncomputable abbrev base := J.width + 2
noncomputable abbrev owner := J.x.owner true
abbrev H := J.C.group
noncomputable abbrev top := J.C.projection.top
noncomputable abbrev points := J.C.projection.points
noncomputable abbrev view := J.C.host.action
noncomputable abbrev topView := J.C.numbered.action

abbrev First := Surjective (J.top.comp (listGroup J.U.generators).subtype)
abbrev Second := Surjective (J.top.comp (listGroup J.V.generators).subtype)

theorem rows_le : J.k ≤ J.n := by
  simpa only [RowSource.Row,Fintype.card_fin] using
    Fintype.card_le_of_surjective _ (J.x.covers true)

theorem host_length : J.C.host.gens.length ≤ (J.width + J.width)^2 := by
  change (Service.fullList _ _ J.C.generated).length ≤ _
  rw [Service.fullList,Service.liftList_length]
  exact J.common_length

theorem top_length : J.C.numbered.gens.length ≤ (J.width + J.width)^2 := by
  change (J.C.source.map J.top).length ≤ _
  rw [List.length_map]
  exact J.host_length

noncomputable def source := J.C.host.gens.map J.view

noncomputable def left := J.U.project J.view

noncomputable def right := J.V.project J.view

def groupEq {G Q : Type} [Group G] [Group Q] [DecidableEq Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (C : x.Common) : DecidableEq C.group := inferInstance

noncomputable def residual (i : Fin J.k) : List (Perm J.n) :=
  letI := groupEq J.C
  (J.T.generators i).map (J.C.presented.P.cut i)

theorem residual_length (i : Fin J.k) : (J.residual i).length ≤ J.width^2 := by
  let := groupEq J.C
  rw [residual,List.length_map]
  exact J.T.short i

noncomputable def firstProjection (h : J.First) : Tables.Fixed.Projection J.d J.width J.s
    (listGroup J.U.generators) J.C.Top where
  base := J.C.subgroupNumbering J.U
  degree := by
    change (Service.fullList _ J.U.generators rfl).length ≤ _
    rw [Service.fullList,Service.liftList_length]
    exact J.first_length
  target := J.topView
  faithful := J.C.numbered.injective
  project := J.top.comp (listGroup J.U.generators).subtype
  onto := h

noncomputable def secondProjection (h : J.Second) : Tables.Fixed.Projection J.d J.width J.s
    (listGroup J.V.generators) J.C.Top where
  base := J.C.subgroupNumbering J.V
  degree := by
    change (Service.fullList _ J.V.generators rfl).length ≤ _
    rw [Service.fullList,Service.liftList_length]
    exact J.second_length
  target := J.topView
  faithful := J.C.numbered.injective
  project := J.top.comp (listGroup J.V.generators).subtype
  onto := h

noncomputable def ofReady {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    {A B : (x.presented true).Side} {u : Perm (F.markCount true)} (l : A.Ready B u)
    (T : l.packet.C.presented.Cuts) : Job where
  d := d
  j := j
  F := F
  x := x
  C := l.packet.C
  T := T
  U := l.first
  V := l.second
  common_length := (A.common_length B l.packet.value).le.trans l.packet.short
  first_length := l.first_length
  second_length := l.second_length

end Job
end GI.Faithful.Linked.CommonData
