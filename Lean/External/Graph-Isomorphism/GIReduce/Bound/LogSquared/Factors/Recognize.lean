module

public import GIReduce.Bound.LogSquared.Factors.Domain

@[expose] public section

/-!
# Detecting natural letters without the regular action in the negative case
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {x : Joint.Section d s H} (z : x.Seed)

open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode

inductive Choice (z : x.Seed) where
  | letters {v : ℕ} (hv : 7 ≤ v) (e : z.T ≃* Alt v)
  | other (ha : ¬ Simple.NaturalAlternating z.T)

def recognize : Choice z := by
  letI := z.equality
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  let D := domain z
  let l := z.generators
  have hl : listGroup l = ⊤ := z.generates
  match h : Detect.recognize D l hl with
  | some v =>
    obtain ⟨hv,he⟩ := (Detect.recognize_iff D l hl).mp h
    let mark := Recognition.locate D l hl (d := v) ⟨v,hv,le_rfl,he⟩
    let sample : Recognition.Sample z.T v := ⟨l,hl,mark.marker,by
      obtain ⟨e⟩ := he
      exact ⟨v,hv,le_rfl,e,mark.triple v hv le_rfl e⟩⟩
    exact .letters (le_trans (by decide) sample.size.1) sample.recognize
  | none =>
    match h₇ : SmallAlt.seven.search D l hl with
    | some e => exact .letters le_rfl e
    | none =>
      match h₈ : SmallAlt.eight.search D l hl with
      | some e => exact .letters (by decide) e
      | none => exact .other (Delta.excluded D l hl h h₇ h₈)


end GI.LogSquared.Wide.Factors
end
