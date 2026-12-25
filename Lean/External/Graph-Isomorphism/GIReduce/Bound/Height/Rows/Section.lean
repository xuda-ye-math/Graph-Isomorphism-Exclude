module

public import GIReduce.Bound.Height.Rows.Terminal

@[expose] public section

/-!
# The row group is a section of one original local group

Only the component at the original slot acts on any position of
the row. Hence both the kernel and the quotient by the inner image
inherit group-theoretic estimates from that single component.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool) (r : x.Row b)

def place : x.S →* F.kernel where
  toFun g := ⟨g.val.val,(x.kernel_iff _).mp g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def location (i : Fin F.m) := (F.localMap i).comp x.place

noncomputable abbrev Parent := F.Part (x.slot b r)

noncomputable abbrev parent : x.S →* x.Parent b r := x.location (x.slot b r)

theorem parent_nontrivial : Nontrivial (x.Parent b r) :=
  F.parent_nontrivial (x.origin b r).val

theorem parent_height : 0 < height (x.Parent b r) := by
  have := x.parent_nontrivial b r
  exact height.positive _

theorem parent_ker : (x.parent b r).ker ≤ (x.rowMap b r).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply (x.rowMap_ker b r g).mpr
  intro a
  apply F.fixedAt_of_read b _ a.val
  intro w _
  have he : F.localMap a.val.val.1 (x.place g) = 1 := by
    rw [x.slot_eq b r a.val a.property]
    exact hg
  have ht := F.terminalRead_move a.val.val (x.place g) w
  rw [he,map_one,MulAut.one_apply,F.terminalRead_apply] at ht
  exact ht.symm

theorem section_of_maps {G A B : Type} [Group G] [Group A] [Group B]
    (f : G →* A) (q : G →* B) (hq : Surjective q) (hk : f.ker ≤ q.ker) :
    IsSection A B := by
  have hl : f.rangeRestrict.ker ≤ q.ker := fun _ h =>
    hk (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp h)))
  obtain ⟨u,hu⟩ := Simple.descend _ f.rangeRestrict_surjective _ hl
  refine ⟨f.range,u,?_⟩
  intro y
  obtain ⟨g,rfl⟩ := hq y
  exact ⟨f.rangeRestrict g,hu g⟩

theorem row_section : IsSection (x.Parent b r) (x.P b r) :=
  section_of_maps _ _ (x.rowMap_onto b r) (x.parent_ker b r)

theorem row_mass : mass (x.P b r) ≤ mass (x.Parent b r) :=
  mass.of_section (x.row_section b r)

theorem row_class : GammaHat d (x.P b r) := by
  obtain ⟨A,f,hf⟩ := x.row_section b r
  exact GammaHat.of_surjective f hf ((j.classBound.subgroup _).subgroup A)

theorem row_order : Nat.card (x.P b r) ≤ Nat.card (x.Parent b r) := by
  obtain ⟨A,f,hf⟩ := x.row_section b r
  exact (Nat.card_le_card_of_surjective f hf).trans A.card_le_card_group

theorem row_log : Nat.clog 2 (Nat.card (x.P b r)) ≤ F.maxLog :=
  (Nat.clog_mono_right _ (x.row_order b r)).trans (F.local_le _)

end GI.Faithful.Ordinary.Frame.RowSource
