module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Points
public import GIReduce.Abelian.Types.Clip
public import GIReduce.Abelian.Types.ReadTop

@[expose] public section

/-!
# A chart for synchronized rows with nonfaithful local permutations

A paired sift reads the retained top. Multiplying independent copies
of the given roots supplies its full kernel. An additional list,
obtained from the base-block probe, supplies the entire denominator.
-/

noncomputable section

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

structure Roster (S : p.Rows I) where
  rows : List I
  complete : ∀ i, i ∈ rows
  roots : List H
  generated : listGroup roots = ⊤
  hidden : List H
  gens : List S.group
  full : listGroup gens = ⊤

namespace Roster

variable {S} (B : S.Roster) [DecidableEq I]

def readTop : (S.numberRows T).range →* Q :=
  ChartAnswer.readTop S.outer (S.numberRows T) (S.numberRows_kernel T)
    B.gens B.full Q.subtype Q.subtype_injective

omit [DecidableEq I] in
theorem readTop_apply (z : S.group) :
    B.readTop T ((S.numberRows T).rangeRestrict z) = S.outer z :=
  ChartAnswer.readTop_apply _ _ _ _ _ _ _ _

def copies (s : List H) := S.insertAll B.rows fun _ => s

omit [AttachmentOrder I] [Fintype I] in
theorem copies_eq : listGroup (B.copies B.roots) = S.outer.ker := by
  apply S.insert_eq _ B.complete _ _ le_rfl
  exact fun _ => iff_of_true (MonoidHom.mem_ker.mpr rfl) fun _ => B.generated.ge (Subgroup.mem_top _)

def chartRoots := (B.copies B.roots).map (S.numberRows T).rangeRestrict

theorem chartRoots_generated : listGroup (B.chartRoots T) = (B.readTop T).ker := by
  rw [chartRoots,listGroup_map,B.copies_eq]
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [MonoidHom.mem_ker,B.readTop_apply]
    exact hz
  intro x hx
  obtain ⟨z,rfl⟩ := (S.numberRows T).rangeRestrict_surjective x
  rw [MonoidHom.mem_ker,B.readTop_apply] at hx
  exact ⟨z,hx,rfl⟩

def chart : Cover.Chart (S.numberRows T).range Q I (m + Fintype.card I * w) where
  view := chartDomain _
  top := B.readTop T
  roots := B.chartRoots T
  generated := B.chartRoots_generated T
  invisible := (B.copies B.hidden).map (S.numberRows T).rangeRestrict
  clip := Masking.restrict S.separately (S.numberRows T) B.rows B.roots
  rows := B.rows
  complete := B.complete

def chartGens := B.gens.map (S.numberRows T).rangeRestrict

omit [DecidableEq I] in
theorem chartGens_eq : listGroup (B.chartGens T) = ⊤ := by
  rw [chartGens,listGroup_map,B.full,Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (S.numberRows T).rangeRestrict_surjective

theorem chart_view : (B.chart T).view.ρ.toPerm = (S.numberRows T).range.subtype :=
  RightAction.toPerm_ofPerm _

theorem chart_top (z : S.group) :
    (B.chart T).top ((S.numberRows T).rangeRestrict z) = S.outer z := B.readTop_apply T z

variable [H.Normal] {K : I → Type} [∀ i, Group (K i)] (D : S.Factors K)
    (hs : D.Supported T) (hr : ∀ i, listGroup B.hidden = (D.project i).ker)

omit [AttachmentOrder I] [Fintype I] in
include hr in
theorem hidden_eq : listGroup (B.copies B.hidden) = D.denote.ker :=
  S.denominator_generated B.rows D (fun _ => B.hidden) B.complete hr

include hr in
theorem valid : (B.chart T).Valid
    (chartDenote D.denote (S.numberRows T) (D.numberRows_denote T hs)) D.top D.product := by
  refine ⟨ChartAnswer.top_comp S.outer (S.numberRows T) (S.numberRows_kernel T)
    B.gens B.full Q.subtype Q.subtype_injective D.denote _ D.top rfl,?_,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := D.denote_onto x
    exact ⟨_,chartDenote_apply _ _ _ z⟩
  · change listGroup ((B.copies B.hidden).map (S.numberRows T).rangeRestrict) = _
    rw [listGroup_map,B.hidden_eq D hr,chartDenote_ker]
  · exact Masking.clips S.separately (S.numberRows T) B.rows B.roots B.complete B.generated
      D.denote _ D.top D.product S.separately_range D.insert (fun _ => rfl)
      D.project D.product_insert

end Roster

end GI.Abelian.Types.Projection.Rows

