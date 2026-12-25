module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Complete

@[expose] public section

/-!
# Testing full top images and synchronizing representatives

Use sifting on the listed top generators. A successful test permits a
lift of the difference of the top representatives into the second group.
The right translation by this lift leaves the second coset unchanged.
-/

namespace GI.Faithful.Numbered

open Function

variable {G Q : Type} [Group G] [Group Q] {d s : ℕ} (M : Numbered d s Q)
    (p : G →* Q) (l : List G)

def topTest : Bool :=
  letI := M.injective.decidableEq
  M.gens.all (M.domain.member (l.map p))

theorem topTest_iff : M.topTest p l = true ↔ Surjective (p.comp (listGroup l).subtype) := by
  let := M.injective.decidableEq
  rw [topTest,List.all_eq_true,← MonoidHom.range_eq_top,MonoidHom.range_comp,
    Subgroup.subtype_range,← listGroup_map]
  simp only [M.domain.member_iff]
  constructor
  · intro h
    apply top_unique
    rw [← M.generated]
    exact (Subgroup.closure_le _).mpr fun g hg => h g hg
  intro h g _
  rw [h]
  exact Subgroup.mem_top _

end GI.Faithful.Numbered

namespace GI.Faithful.Linked.Presented.Common

open Function

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (C : x.Common)
    (U V : GeneratorCoset C.group)

def subgroupNumbering : Numbered d (s+n) (listGroup U.generators) :=
  C.host.subgroup _ _ rfl

def synchronize : C.group :=
  ((C.subgroupNumbering V).lifting C.numbered
    (C.projection.top.comp (listGroup V.generators).subtype)).pick
    (C.projection.top U.rep * (C.projection.top V.rep)⁻¹) * V.rep

theorem synchronize_mem : C.synchronize U V ∈ V.solutions :=
  (mul_mem_rightSet _ _ _).mpr (Subtype.property _)

theorem synchronize_eq :
    V.solutions = RightSet (listGroup V.generators) (C.synchronize U V) :=
  rightSet_eq_of_mem (C.synchronize_mem U V)

theorem synchronize_top (hV : Surjective (C.projection.top.comp (listGroup V.generators).subtype)) :
    C.projection.top (C.synchronize U V) = C.projection.top U.rep := by
  let p := C.projection.top.comp (listGroup V.generators).subtype
  let v := (C.subgroupNumbering V).lifting C.numbered p
  let q := C.projection.top U.rep * (C.projection.top V.rep)⁻¹
  have he : C.projection.top (v.pick q).val = q :=
    (C.subgroupNumbering V).lifted C.numbered p hV q
  change C.projection.top ((v.pick q).val * V.rep) = _
  rw [map_mul,he]
  exact inv_mul_cancel_right _ _

end GI.Faithful.Linked.Presented.Common
