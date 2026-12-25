module

public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Chief
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Base
public import GIMachine.First.Affine.Chart.Letters.Section
public import Isomorphism.Quartic.Affine.Recognize.Candidates

@[expose] public section

/-!
# The simple factor displayed by an interval of the normal chain

The action upstairs has the full cover degree. The alternating recognition
search uses the smaller composition bound d. Its frame and the mathematical
chief step share the search hit and the resulting order on letters.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Chief.Recovered

open GI.Faithful GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open Formula First First.Affine.Chart

structure Case where
  d : ℕ
  hd : 5 ≤ d
  main : GI.CFSG.Factors
  N : ℕ
  t : TopQuestion d
  B : Slice t.J
  U : Slice t.J
  w : PerfectStep B U
  z : t.AtSlice U

namespace Case

variable (x : Case)

abbrev context := x.w.context
abbrev seed := x.context.seed
abbrev action := GI.Enumeration.Inflation.action x.main x.hd x.w
abbrev number := Inflated.number x.t x.action x.N

theorem seed_le : x.seed.order ≤ GI.Enumeration.workScale x.d := by
  obtain ⟨f,hf⟩ := x.w.embeds_seed x.seed
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin] at h
  rw [x.seed.exact_order]
  exact h.trans (GI.Enumeration.factorial_le_work x.d)

abbrev small := x.seed.order ≤ (Scales.mk x.d).P ^ sparseExponent orderPower 0

theorem small_action (hs : x.small) : x.action = x.w.numbered x.seed hs := by
  unfold action GI.Enumeration.Inflation.action PerfectStep.recover PerfectStep.identify
  split
  · rfl
  · exact False.elim (‹¬ x.small› hs)

variable (hs : ¬ x.small)

def frame : Letters.Frame where
  s := x.t.J.degree
  d := x.d
  A := x.seed.K
  T := x.seed.T
  eqT := x.seed.equality
  p := x.w.presentation x.seed x.hd x.main.aut.order (Nat.lt_of_not_ge hs)
  hit := (x.w.presentation x.seed x.hd x.main.aut.order (Nat.lt_of_not_ge hs)).search.hit

theorem frame_act :
    (x.frame hs).act = x.context.upperBase.action.comp x.seed.K.subtype := by
  apply MonoidHom.ext
  intro g
  change (RightAction.ofPerm x.context.upperBase.action).toPerm g.val = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem frame_gens :
    (x.frame hs).p.gens.map (x.frame hs).act = x.seed.gens.map x.context.upperBase.action := by
  rw [frame_act]
  exact Seed.groupMap x.context x.seed

theorem frame_low :
    (x.frame hs).p.low.map (x.frame hs).act = x.context.factor.lower.map x.context.base.action := by
  rw [frame_act, ← Seed.lowerMap]
  change x.seed.groupLow.map (x.context.upperBase.action.comp x.seed.K.subtype) = _
  rw [Joint.Section.Seed.groupLow, List.map_map]
  change (GI.Tables.inside x.context.project.ker x.context.relations
    x.context.kernel_generated).map (x.context.upperBase.action ∘ x.context.project.ker.subtype) = _
  rw [← List.map_map, GI.Tables.inside_map]

abbrev letterCount := (x.frame hs).z.points.length

theorem seven : 7 ≤ x.letterCount hs := (by decide : 7 ≤ 9).trans (x.frame hs).z.size.1

theorem large_action : x.action =
    x.w.letters x.seed orderPower x.hd (x.seven hs) (x.frame hs).z.recognize := by
  unfold action GI.Enumeration.Inflation.action PerfectStep.recover PerfectStep.identify
  split
  · exact False.elim (hs ‹x.small›)
  · rfl

end Case

variable {α : Type} {Γ : Context α} (x : α → Case)

theorem ready (h : View Γ (fun i => (x i).context))
    (hd : Num Γ (fun i => (x i).d)) (hs : ∀ i, ¬ (x i).small) :
    Letters.Ready Γ (fun i => (x i).frame (hs i)) := by
  apply Letters.ready Locate.candidatesComputer _ (fun _ => rfl) (fun _ => rfl) h.size hd
  · apply Word.congr h.roots
    intro i
    exact congrArg (Codec.permutation _).list.put ((x i).frame_gens (hs i)).symm
  · apply Word.congr h.lower
    intro i
    exact congrArg (Codec.permutation _).list.put ((x i).frame_low (hs i)).symm

end GI.RAM.QuarticProjection.Inflation.Chief.Recovered
