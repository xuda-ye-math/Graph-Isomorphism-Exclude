module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Native
public import GITheory.Vector.Source.Selection.Skipped.Charge

@[expose] public section

/-!
# Selecting nonabelian slots in a complete chief series

An active layer has native dimension at least two. Among these layers,
precisely the perfect sections are nonabelian. Choose a simple power
presentation of each such section, retaining the original normal
endpoints and their order. The resulting slots count all simple factors
of the active nonabelian sections with their multiplicities.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.ChiefStep GI.Vector.Source.Selection

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

abbrev ActivePerfect := {i : Fin C.n // 2 ≤ C.nativeDim i ∧
  Group.IsPerfect (sectionGroup (C.lower i).group (C.upper i).group)}

instance activePerfectFintype : Fintype C.ActivePerfect := Fintype.ofFinite _

theorem perfect_iff_nonabelian (i : Fin C.n) :
    Group.IsPerfect (sectionGroup (C.lower i).group (C.upper i).group) ↔
      ¬ IsMulCommutative (sectionGroup (C.lower i).group (C.upper i).group) := by
  let _ := section_normal (B := (C.lower i).group) (U := (C.upper i).group)
  have ht := (C.minimal i).nontrivial
  have : Nontrivial (sectionGroup (C.lower i).group (C.upper i).group) :=
    (sectionGroup (C.lower i).group (C.upper i).group).nontrivial_iff_ne_bot.mpr ht
  constructor
  · intro hp h
    exact top_ne_bot (hp.commutator_eq_top.symm.trans ((commutator_eq_bot_iff _).mpr h))
  intro h
  exact ((C.kind i).resolve_left h).1

structure PerfectModel (i : C.ActivePerfect) where
  T : Type
  group : Group T
  finite : Finite T
  simple : IsSimpleGroup T
  perfect : Group.IsPerfect T
  r : ℕ
  positive : 0 < r
  model : sectionGroup (C.lower i.val).group (C.upper i.val).group ≃* (Fin r → T)

theorem perfectModel_exists (i : C.ActivePerfect) : Nonempty (C.PerfectModel i) := by
  let _ := section_normal (B := (C.lower i.val).group) (U := (C.upper i.val).group)
  have hn := (C.perfect_iff_nonabelian i.val).mp i.property.2
  obtain ⟨T,_,_,_,_,J,_,_,⟨e⟩⟩ := (C.minimal i.val).power hn
  let _ := Fintype.ofFinite J
  refine ⟨⟨T,inferInstance,inferInstance,inferInstance,inferInstance,Fintype.card J,
    Fintype.card_pos,?_⟩⟩
  exact e.trans (MulEquiv.arrowCongr (Fintype.equivFin J) (MulEquiv.refl T))

def perfectModel (i : C.ActivePerfect) : C.PerfectModel i :=
  Classical.choice (C.perfectModel_exists i)

def activeSeries : Series N.G C.ActivePerfect where
  lower i := (C.lower i.val).group
  upper i := (C.upper i.val).group
  chief i := C.step i.val
  before _ _ h := C.ordered h
  T i := (C.perfectModel i).T
  group i := (C.perfectModel i).group
  finite i := (C.perfectModel i).finite
  simple i := (C.perfectModel i).simple
  perfect i := (C.perfectModel i).perfect
  r i := (C.perfectModel i).r
  model i := (C.perfectModel i).model

theorem activeSeries_positive (i : C.ActivePerfect) : 0 < C.activeSeries.r i :=
  (C.perfectModel i).positive

abbrev activeSlots := C.activeSeries.Slot Finset.univ

theorem active_selection : ∃ S, C.activeSeries.Greedy Finset.univ S :=
  C.activeSeries.exists_greedy Finset.univ

def selectedLayers : Finset C.ActivePerfect := C.active_selection.choose

theorem selected_greedy : C.activeSeries.Greedy Finset.univ C.selectedLayers :=
  C.active_selection.choose_spec

abbrev selectedSlots := C.activeSeries.Slot C.selectedLayers

def selectedEmbedding : C.selectedSlots ↪ C.activeSlots :=
  C.activeSeries.slotEmbedding C.selected_greedy

abbrev selectedPreimage := C.activeSeries.star C.selectedLayers

abbrev selectedRead : C.selectedPreimage →* ∀ x : C.selectedSlots, C.activeSeries.slotType x :=
  C.activeSeries.read C.selected_greedy

theorem selectedRead_onto : Function.Surjective C.selectedRead :=
  C.activeSeries.read_onto C.selected_greedy

theorem selectedRead_coordinate (g : C.selectedPreimage) (i : C.selectedLayers)
    (x : C.activeSeries.M i) (j : Fin (C.activeSeries.r i)) :
    C.activeSeries.action i g.val x j =
      C.selectedRead g ⟨i,j⟩ * x j * (C.selectedRead g ⟨i,j⟩)⁻¹ :=
  C.activeSeries.read_coordinate C.selected_greedy g i x j

theorem active_slot_product {c : ℕ} (outer : GI.Simple.OuterOrder.{0} c) :
    (∏ x : C.activeSlots, GI.Simple.minIndex (C.activeSeries.slotType x)) ≤
      (∏ x : C.selectedSlots, GI.Simple.minIndex (C.activeSeries.slotType x)) ^ (257+c) :=
  C.activeSeries.slot_product C.selected_greedy outer

end GI.Vector.Affine.Frame.Chief
