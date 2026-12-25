module

public import GIReduce.Bound.Ordinary.Product

@[expose] public section

/-!
# The trivial-top ordinary task

An arbitrary internal intersection is a one-coordinate frame over a
trivial top. The action of the cover on its points can be much larger
than the represented group. The local log order counts the quotient.
-/

namespace GI.Faithful.Ordinary

variable {d : ℕ} (j : Internal d)

theorem generators_le : j.cover.generators.length ≤ j.measure := by
  simp only [Internal.measure,Internal.payload,Payload.encode,Payload.bodyCodec,Payload.cosetCodec,
    Codec.pair,Codec.via,Codec.list,GeneratorCoset.project,List.length_append,List.length_map,
    Codec.nat_length]
  omega

def whole : Frame j where
  kernel := ⊤
  normal := Subgroup.normal_top
  full := le_top
  generators := j.cover.generators
  generated := j.cover.generated
  short := (generators_le j).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  degree := 0
  degree_le := Nat.zero_le _
  top := 1
  via := le_top
  m := 1
  count := Nat.succ_pos _
  owner _ := 0
  slots := 1
  equivariant _ _ := rfl
  trivial := fun _ _ => rfl
  factor _ := j.cover.project.comp (⊤ : Subgroup j.cover.group).subtype
  lift _ k := k
  value _ _ := rfl
  same _ _ := rfl
  different := fun a b hab => (hab (Subsingleton.elim a b)).elim
  separate := fun _ => ⟨fun h => h 0,fun h _ => h⟩
  conjugate := by
    intro g k l hl a
    change j.cover.project l.val = j.cover.project g * j.cover.project k.val * _
    rw [hl,map_mul,map_mul,map_inv]
  pointwise := by
    intro a k h
    have he : k.val = 1 :=
      Subtype.ext (Equiv.ext fun y => h y (Subsingleton.elim _ _))
    change j.cover.project k.val = 1
    rw [he,map_one]

theorem whole_top : (whole j).topLog = 0 := by
  change Nat.clog 2 (Nat.card (j.cover.group ⧸ (⊤ : Subgroup j.cover.group))) = 0
  rw [← Subgroup.index_eq_card,Subgroup.index_top]
  decide

theorem whole_range (a : Fin (whole j).m) : (whole j).Part a = ⊤ := by
  apply MonoidHom.range_eq_top.mpr
  intro y
  obtain ⟨g,rfl⟩ := j.cover.project_surjective y
  exact ⟨⟨g,Subgroup.mem_top _⟩,rfl⟩

theorem whole_local (a : Fin (whole j).m) : (whole j).localLog a = j.logOrder := by
  rw [Frame.localLog,whole_range,Subgroup.card_top]
  rfl

theorem whole_max : (whole j).maxLog = j.logOrder := by
  apply le_antisymm
  · exact Finset.sup_le fun a _ => (whole_local j a).le
  · let a : Fin (whole j).m := (0 : Fin 1)
    exact (whole_local j a).ge.trans ((whole j).local_le a)

end GI.Faithful.Ordinary
