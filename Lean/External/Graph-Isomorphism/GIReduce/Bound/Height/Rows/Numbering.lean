module

public import GIReduce.Bound.Height.Rows.Centralizer
public import GITheory.Table.Fixed.OrbitLayer

@[expose] public section

/-!
# Numbering the positions and letters of a stage

Enumerate the local simple slots and then their letters. All lists are
finite and explicit, including when a scheduled part is trivial.
-/

namespace GI.Faithful.Rows

variable {X : Type} [DecidableEq X] (l : List X) (h : ∀ x, x ∈ l)

def rank : X ≃ Fin l.dedup.length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (h x))⟩
  invFun := l.dedup.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (List.nodup_dedup _) i)

end GI.Faithful.Rows

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Rows

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

noncomputable def axisList : List F.Axis :=
  (List.finRange F.m).sigma fun i => List.finRange (F.factors i).maps.length

theorem mem_axisList (a : F.Axis) : a ∈ F.axisList := by
  obtain ⟨i,l⟩ := a
  exact List.mem_sigma.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

noncomputable def positionList : List (F.Active b) :=
  F.axisList.filterMap fun a => if h : F.axisLate a = b then some ⟨a,h⟩ else none

theorem mem_positionList (a : F.Active b) : a ∈ F.positionList b :=
  List.mem_filterMap.mpr ⟨a.val,F.mem_axisList a.val,dite_eq_left a.property⟩

noncomputable def markList : List (F.Mark b) :=
  (F.positionList b).sigma fun a => List.finRange (F.alphabet a.val).points.length

theorem mem_markList (p : F.Mark b) : p ∈ F.markList b := by
  obtain ⟨a,i⟩ := p
  exact List.mem_sigma.mpr ⟨F.mem_positionList b a,List.mem_finRange _⟩

noncomputable def positionCount := (F.positionList b).dedup.length
noncomputable def markCount := (F.markList b).dedup.length

noncomputable def positionNumber : F.Active b ≃ Fin (F.positionCount b) :=
  rank (F.positionList b) (F.mem_positionList b)

noncomputable def markNumber : F.Mark b ≃ Fin (F.markCount b) := rank (F.markList b) (F.mem_markList b)

theorem positionCount_eq : F.positionCount b = Nat.card (F.Active b) :=
  (Nat.card_fin _).symm.trans (Nat.card_congr (F.positionNumber b).symm)

theorem markCount_eq : F.markCount b = Nat.card (F.Mark b) :=
  (Nat.card_fin _).symm.trans (Nat.card_congr (F.markNumber b).symm)

noncomputable def numberedPositions : j.cover.group →* Equiv.Perm (Fin (F.positionCount b)) :=
  (F.positionNumber b).permCongrHom.toMonoidHom.comp (F.activeSlots b)

noncomputable def numberedMarks : j.cover.group →* Equiv.Perm (Fin (F.markCount b)) :=
  (F.markNumber b).permCongrHom.toMonoidHom.comp (F.marked b)

theorem numberedPositions_apply (g : j.cover.group) (a : F.Active b) :
    F.numberedPositions b g (F.positionNumber b a) = F.positionNumber b (F.activeSlots b g a) :=
  congrArg (F.positionNumber b ∘ F.activeSlots b g) ((F.positionNumber b).symm_apply_apply a)

theorem numberedMarks_apply (g : j.cover.group) (p : F.Mark b) :
    F.numberedMarks b g (F.markNumber b p) = F.markNumber b (F.marked b g p) :=
  congrArg (F.markNumber b ∘ F.marked b g) ((F.markNumber b).symm_apply_apply p)

theorem numberedMarks_ker : (F.numberedMarks b).ker = (F.marked b).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,numberedMarks,MonoidHom.comp_apply]
  exact map_eq_one_iff _ (F.markNumber b).permCongrHom.injective

theorem numberedMarks_class : GammaHat d (F.numberedMarks b).range := by
  have hk : j.cover.denominator ≤ (F.numberedMarks b).rangeRestrict.ker := by
    intro g hg
    exact Subtype.ext (MonoidHom.mem_ker.mp ((F.numberedMarks_ker b).ge (F.marked_full b hg)))
  apply GammaHat.of_surjective
    (j.cover.descend (F.numberedMarks b).rangeRestrict hk) _ j.classBound
  intro y
  obtain ⟨g,hg⟩ := (F.numberedMarks b).rangeRestrict_surjective y
  exact ⟨j.cover.project g,hg⟩

end GI.Faithful.Ordinary.Frame
