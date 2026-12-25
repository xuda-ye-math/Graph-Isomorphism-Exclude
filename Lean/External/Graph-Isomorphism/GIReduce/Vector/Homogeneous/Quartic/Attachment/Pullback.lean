module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Normalize
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Layout

@[expose] public section

/-!
# The simultaneous intersection in a synchronized chart

The simultaneous subgroup is specified by an arbitrary homomorphism
surjecting onto the top. The chart need not realize the denoted quotient
faithfully. The solution coset is a full preimage, and paired sifting
returns its full pullback along the simultaneous homomorphism.
-/

noncomputable section

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

namespace Roster

open GI.Service GI.FiniteAlgebra.Transport

variable {S} (B : S.Roster) [DecidableEq I] [H.Normal]
    {K : I → Type} [∀ i, Group (K i)] (D : S.Factors K)
    (hs : D.Supported T) (hr : ∀ i, listGroup B.hidden = (D.project i).ker)

abbrev quotient := chartDenote D.denote (S.numberRows T) (D.numberRows_denote T hs)

variable {V X : Type} [Group V] [Fintype X] [DecidableEq X]
    (f : V →* S.group) (s : List V) (L : Domain V X) (c : GeneratorCoset S.group)

def issue : Request (S.numberRows T).range :=
  chartRequest f (S.numberRows T) s (c.project (S.numberRows T).rangeRestrict)

def lifts : Lifts (B.chart T).top (issue T f s c).left :=
  Lifts.compute (S.numberRows T).range.subtype Q.subtype (S.numberRows T).range.subtype_injective
    Q.subtype_injective (B.chart T).top (issue T f s c).first

def test : Test (S.numberRows T).range :=
  (issue T f s c).pairTest (B.chart T).top (B.lifts T f s c)

def recover (a : Tables.Answer (S.numberRows T).range) : Tables.Answer V :=
  ChartAnswer.pullOne f (S.numberRows T) s (B.copies B.hidden) L (B.chart T).view
    ((issue T f s c).restore (B.chart T).top (B.lifts T f s c) a)

variable (hc : c.solutions = S.solutions)

omit [DecidableEq I] in
include hc in
theorem denoted :
    quotient T D hs '' (c.project (S.numberRows T).rangeRestrict).solutions =
      D.denote '' S.solutions := by
  rw [GeneratorCoset.project_correct,hc,Set.image_image]
  exact congrArg (fun g => g '' S.solutions)
    (funext (chartDenote_apply D.denote (S.numberRows T) (D.numberRows_denote T hs)))

omit [AttachmentOrder I] [Fintype I] [DecidableEq I] in
include hc in
theorem fullRows : D.denote ⁻¹' (D.denote '' S.solutions) = S.solutions := by
  have hw : c.rep ∈ S.solutions := hc.le (mem_rightSet_self _ _)
  rw [← D.projected_coset hw,D.full_preimage]

omit [DecidableEq I] in
include hc in
theorem issue_full : (issue T f s c).Full (quotient T D hs) := by
  change quotient T D hs ⁻¹' (quotient T D hs ''
    (c.project (S.numberRows T).rangeRestrict).solutions) =
    (c.project (S.numberRows T).rangeRestrict).solutions
  rw [denoted T D hs c hc,GeneratorCoset.project_correct,hc]
  ext x
  obtain ⟨z,rfl⟩ := (S.numberRows T).rangeRestrict_surjective x
  rw [Set.mem_preimage,quotient,chartDenote_apply]
  constructor
  · intro h
    exact ⟨z,(fullRows D c hc).le h,rfl⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨y,hy,?_⟩
    rw [← chartDenote_apply D.denote (S.numberRows T) (D.numberRows_denote T hs) y,
      he,chartDenote_apply]

include hs hr hc in
theorem right_full : listGroup (B.chart T).invisible ≤ listGroup (B.test T f s c).right.generators := by
  rw [(B.valid T D hs hr).denominator]
  exact (issue T f s c).pairTest_full (B.chart T).top (B.lifts T f s c) _
    (issue_full T D hs f s c hc)

variable (hs₀ : listGroup s = ⊤) (hf : Function.Surjective (S.outer.comp f))

include hs₀ hf

omit [H.Normal] in
theorem onto : (issue T f s c).left.map (B.chart T).top = ⊤ := by
  have he : (B.chart T).top.comp ((S.numberRows T).rangeRestrict.comp f) = S.outer.comp f :=
    MonoidHom.ext fun x => B.chart_top T (f x)
  rw [issue,Request.left,chartRequest,listGroup_map,Subgroup.map_map,he]
  rw [hs₀,Subgroup.map_top_of_surjective _ hf]

include hr in
theorem common :
    let q := quotient T D hs
    let z := B.test T f s c
    (Match.side q z.left).map D.top = (Match.side q z.right).map D.top ∧
      z.left.rep = 1 ∧ D.top (q z.right.rep) = 1 :=
  (issue T f s c).pairTest_normal _ (B.lifts T f s c) _ D.top
    (B.valid T D hs hr).top (B.onto T f s c hs₀ hf)

include hs hr hc in
theorem recover_exact (a : Tables.Answer (S.numberRows T).range)
    (ha : (B.test T f s c).Correct a) : answers (B.recover T f s L c a) = f ⁻¹' S.solutions := by
  have h := (issue T f s c).pairTest_sound _ (B.lifts T f s c) _ D.top
    (B.valid T D hs hr).top (B.onto T f s c hs₀ hf) (issue_full T D hs f s c hc) a ha
  rw [recover,ChartAnswer.pullOne_exact _ _ _ _ _ _
    (c.project (S.numberRows T).rangeRestrict) D.denote (D.numberRows_denote T hs)
    hs₀ (B.hidden_eq D hr) _ h]
  change f ⁻¹' (D.denote ⁻¹' (quotient T D hs ''
    (c.project (S.numberRows T).rangeRestrict).solutions)) = _
  rw [denoted T D hs c hc,fullRows D c hc]

end Roster

end GI.Abelian.Types.Projection.Rows

