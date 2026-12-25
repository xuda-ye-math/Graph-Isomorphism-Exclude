module

public import GIReduce.Table.Fixed.Joint.Forward
public import GIReduce.Table.Fixed.Projection

@[expose] public section

/-!
# Representing an extension by its joint image

P carries a projection onto H and a label action on n points. The
request group is the image in H × Z, where Z is the label image.
Sifting decides membership in the joint image and computes lifts for
the projection to H. No faithful representation of P is required.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful

structure Extension (d : ℕ) (H P : Type) [Group H] [Group P] where
  gens : List P
  generated : listGroup gens = ⊤
  classBound : GammaHat d P
  first : P →* H
  onto : Function.Surjective first

namespace Extension

variable {G H P : Type} [Group G] [Group H] [Group P] {d s n : ℕ}
    {R : Numbered d s G} (E : Extension d H P) (ρ : RightAction P (Fin n))

def labels : LocalBase d where
  degree := n
  group := ρ.toPerm.range
  classBound := Image.class_image ρ E.classBound
  gens := E.gens.map ρ.toPerm.rangeRestrict
  generated := by
    rw [listGroup_map,E.generated,Subgroup.map_top_of_surjective _ ρ.toPerm.rangeRestrict_surjective]

theorem label_length : (E.labels ρ).gens.length = E.gens.length := List.length_map _

def pair : P →* H × (E.labels ρ).group := E.first.prod ρ.toPerm.rangeRestrict

abbrev joint := (E.pair ρ).range

abbrev send := (E.pair ρ).rangeRestrict

theorem send_onto : Function.Surjective (E.send ρ) := (E.pair ρ).rangeRestrict_surjective

def generators := E.gens.map (E.send ρ)

theorem length : (E.generators ρ).length = E.gens.length := List.length_map _

theorem generated_joint : listGroup (E.generators ρ) = ⊤ := by
  rw [generators,listGroup_map,E.generated,Subgroup.map_top_of_surjective _ (E.send_onto ρ)]

def project : E.joint ρ →* H := (MonoidHom.fst H _).comp (E.joint ρ).subtype

def auxiliary : E.joint ρ →* (E.labels ρ).group :=
  (MonoidHom.snd H _).comp (E.joint ρ).subtype

theorem project_send (x : P) : E.project ρ (E.send ρ x) = E.first x := rfl

theorem auxiliary_send (x : P) : E.auxiliary ρ (E.send ρ x) = ρ.toPerm.rangeRestrict x := rfl

theorem project_onto : Function.Surjective (E.project ρ) := by
  intro g
  obtain ⟨x,rfl⟩ := E.onto g
  exact ⟨E.send ρ x,rfl⟩

variable (S : Scope R H)

def recognize (x : H × (E.labels ρ).group) :=
  Fibers.member (addAuxiliary S.base (E.labels ρ)) (E.gens.map (E.pair ρ)) x

theorem recognize_iff (x : H × (E.labels ρ).group) : E.recognize ρ S x ↔ x ∈ E.joint ρ := by
  rw [recognize,Fibers.member_spec,listGroup_map,E.generated,Subgroup.map_top]

def scope : Scope (addAuxiliary R (E.labels ρ)) (E.joint ρ) where
  embed := (S.embed.prodMap (MonoidHom.id _)).comp (E.joint ρ).subtype
  back z :=
    let x := (S.back z.1,z.2)
    if h : E.recognize ρ S x then ⟨x,(E.recognize_iff ρ S x).mp h⟩ else 1
  inverse := by
    intro z
    change (if h : E.recognize ρ S (S.back (S.embed z.val.1),z.val.2) then
      ⟨_,(E.recognize_iff ρ S _).mp h⟩ else 1) = z
    rw [S.inverse]
    exact dite_eq_left ((E.recognize_iff ρ S _).mpr z.property)
  gens := E.generators ρ
  generated := E.generated_joint ρ

def projection : Projection d (s + n) s (E.joint ρ) H where
  base := (E.scope ρ S).base
  degree := (E.scope ρ S).length
  target := S.base.action
  faithful := S.base.injective
  project := E.project ρ
  onto := E.project_onto ρ

end Extension

end GI.Tables.Fixed.Joint
