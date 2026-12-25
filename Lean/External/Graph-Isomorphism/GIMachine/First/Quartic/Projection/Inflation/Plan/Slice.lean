module

public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived
public import GIReduce.Bound.Solvable.Search

@[expose] public section

/-!
# Visible generators of the normal intervals

The ambient permutation action remains fixed throughout the search.
The generator lists keep the order of the reductions and of the
normal closures on that action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Plan

open Formula Image GI.Faithful GI.Faithful.Layer

section Domain

variable {d : ℕ} (J : TopBase d)

def view : Atom.View where
  G := J.cover.group
  X := Fin J.degree
  D := J.domain
  n := J.degree
  e := Equiv.refl _
  order := by simp [TopBase.domain]

theorem view_act : (view J).act = J.cover.group.subtype := by
  change (Equiv.refl (Fin J.degree)).permCongrHom.toMonoidHom.comp
    (RightAction.ofPerm J.cover.group.subtype).toPerm = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem reduce_map (l : List J.cover.group) :
    (J.domain.reduce l).map J.cover.group.subtype =
      compressGenerators (l.map J.cover.group.subtype) :=
  Atom.Grow.reduce_map J.domain _ J.cover.group.subtype_injective _

theorem normal_map (l : List J.cover.group) :
    (J.domain.normal J.cover.generators l).map J.cover.group.subtype =
      Image.normal (J.cover.generators.map J.cover.group.subtype)
        (l.map J.cover.group.subtype) :=
  Image.normal_map J.domain.ρ J.domain.faithful J.domain.points J.domain.covers
    _ J.cover.group.subtype_injective (Fintype.card_fin _) _ _

end Domain

variable {α : Type} {Γ : Context α} {d : α → ℕ} {J : ∀ a, TopBase (d a)}

abbrev Given (Γ : Context α) {d : α → ℕ} {J : ∀ a, TopBase (d a)}
    (B : ∀ a, Slice (J a)) :=
  PermList Γ (fun a => (B a).gens.map (J a).cover.group.subtype)

structure Data (Γ : Context α) {d : α → ℕ} (J : ∀ a, TopBase (d a)) : Prop where
  degree : Num Γ (fun a => (J a).degree)
  gens : PermList Γ (fun a => (J a).cover.generators.map (J a).cover.group.subtype)

theorem Data.pull {β : Type} {Δ : Context β} (h : Data Γ J)
    (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Data Δ (fun z => J (e z)) :=
  ⟨h.degree.pull e r hr, Word.pull h.gens e r hr⟩

theorem Data.reindex {β : Type} (h : Data Γ J) (e : β → α) :
    Data (Γ.reindex e) (fun z => J (e z)) :=
  ⟨h.degree.reindex e, h.gens.reindex e⟩

theorem full (hn : Num Γ (fun a => (J a).degree))
    (hg : PermList Γ (fun a => (J a).cover.generators.map (J a).cover.group.subtype)) :
    Given Γ (fun a => Slice.full (J a)) := by
  apply Word.congr (hg.compressed hn)
  intro a
  exact congrArg (Codec.permutation _).list.put (reduce_map (J a) _).symm

theorem start (hn : Num Γ (fun a => (J a).degree))
    (hr : PermList Γ (fun a => (J a).cover.relations.map (J a).cover.group.subtype)) :
    Given Γ (fun a => Slice.start (J a)) := by
  apply Word.congr (hr.compressed hn)
  intro a
  exact congrArg (Codec.permutation _).list.put (reduce_map (J a) _).symm

variable {B U V : ∀ a, Slice (J a)}

theorem Data.included (h : Data Γ J) (hb : Given Γ B) (hu : Given Γ U) :
    Num Γ (fun a => bit ((B a).group ≤ (U a).group)) := by
  apply (hb.included hu h.degree).congr
  intro a
  rw [listGroup_map, listGroup_map, (B a).generated, (U a).generated,
    Subgroup.map_le_map_iff_of_injective (J a).cover.group.subtype_injective]

theorem Data.grow (h : Data Γ J) (hb : Given Γ B) (g : ∀ a, (J a).cover.group)
    (hg : Scan.Table Γ (fun a => (J a).cover.group.subtype (g a))) :
    Given Γ (fun a => (B a).grow (g a)) := by
  apply Word.congr (h.gens.normal (hb.cons hg) h.degree)
  intro a
  simp only [Slice.grow, normal_map, List.map_cons]

theorem Data.stable (h : Data Γ J) : Given Γ (fun a => Layer.tail (J a)) := by
  let v := fun a => view (J a)
  let s := fun a => (J a).cover.generators
  have hg : PermList Γ (fun a => (s a).map (v a).act) := by
    apply Word.congr h.gens
    intro a
    simp only [v, view_act]
    rfl
  have hk := (h.degree.mul h.degree).congr (fun a => (pow_two (J a).degree).symm)
  apply Word.congr (Affine.Chart.Locate.Subgroup.derived_word v s _ h.degree hg hk)
  intro a
  simp only [v, view_act]
  rfl

theorem Data.join (h : Data Γ J) (hb : Given Γ B) (hv : Given Γ V) (hu : Given Γ U) :
    PermList Γ (fun a => ((J a).domain.reduce ((B a).gens ++
      (J a).domain.normal (J a).cover.generators
        (NormalList.commutators (V a).gens (U a).gens))).map (J a).cover.group.subtype) := by
  have hw := h.gens.normal (hv.commutators hu h.degree) h.degree
  apply Word.congr ((hb.append hw).compressed h.degree)
  intro a
  simp only [reduce_map, List.map_append, normal_map, Atom.Grow.commutators_map]

theorem Data.derived (h : Data Γ J) (hb : Given Γ B) (hu : Given Γ U) :
    Given Γ (fun a => (B a).derived (U a)) :=
  h.join hb hu hu

theorem Data.cut (h : Data Γ J) (hb : Given Γ B) (hu : Given Γ U) :
    Given Γ (fun a => (B a).cut (U a)) :=
  h.join hb h.stable hu

end GI.RAM.First.Quartic.Inflation.Plan
