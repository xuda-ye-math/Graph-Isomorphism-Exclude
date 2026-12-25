module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic

@[expose] public section

/-!
# The four original lists and the two representatives

All six pieces come from the internal presentation. Splitting the
two cosets preserves the original generators and their order.
-/

namespace GI.Quartic.Large.Linear.Engine

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful

variable {α : Type} {Γ : Context α} {x : α → Sample}

structure Input (Γ : Context α) (x : α → Sample) : Prop where
  n : Num Γ (fun i => (x i).j.degree)
  generators : Image.PermList Γ (fun i =>
    (x i).j.cover.generators.map (x i).j.cover.group.subtype)
  relations : Image.PermList Γ (fun i =>
    (x i).j.cover.relations.map (x i).j.cover.group.subtype)
  left : Word Γ (fun i => (Payload.cosetCodec (x i).j.degree).put
    ((x i).j.left.project (x i).j.cover.group.subtype))
  right : Word Γ (fun i => (Payload.cosetCodec (x i).j.degree).put
    ((x i).j.right.project (x i).j.cover.group.subtype))

theorem parse (h : Word Γ (fun i => (x i).j.payload.encode)) : Input Γ x := by
  let w := fun i => (x i).j.payload
  have hn : Num Γ (fun i => (w i).degree) := h.headField.congr (fun _ => field_zero _ _)
  let y := fun i => (Payload.cosetCodec (w i).degree).put (w i).data.2.2.2
  let pair := fun i => (Payload.cosetCodec (w i).degree).put (w i).data.2.2.1 ++ y i
  let rest := fun i => (Codec.permutation (w i).degree).list.put (w i).data.2.1 ++ pair i
  have body : Word Γ (fun i => (Codec.permutation (w i).degree).list.put (w i).data.1 ++ rest i) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  obtain ⟨hg,hr⟩ := FourLists.split_list hn (fun i => (w i).data.1) rest body
  obtain ⟨hd,hc⟩ := FourLists.split_list hn (fun i => (w i).data.2.1) pair hr
  have hy := (FourLists.split_coset hn (fun i => (w i).data.2.2.1) y hc).2
  exact ⟨hn,hg,hd,(Restrict.before_word hc hy).congr (fun _ => Restrict.before_append _ _),hy⟩

theorem Given.input (h : Given Γ x phase) : Input Γ x := parse h.payload

theorem Given.generators (h : Given Γ x phase) :
    Image.PermList Γ (fun i => (x i).j.cover.generators.map (x i).j.cover.group.subtype) :=
  h.input.generators

theorem Given.relations (h : Given Γ x phase) :
    Image.PermList Γ (fun i => (x i).j.cover.relations.map (x i).j.cover.group.subtype) :=
  h.input.relations

theorem Given.left (h : Given Γ x phase) :
    Word Γ (fun i => (Payload.cosetCodec (x i).j.degree).put
      ((x i).j.left.project (x i).j.cover.group.subtype)) := h.input.left

theorem Given.right (h : Given Γ x phase) :
    Word Γ (fun i => (Payload.cosetCodec (x i).j.degree).put
      ((x i).j.right.project (x i).j.cover.group.subtype)) := h.input.right

end GI.Quartic.Large.Linear.Engine
