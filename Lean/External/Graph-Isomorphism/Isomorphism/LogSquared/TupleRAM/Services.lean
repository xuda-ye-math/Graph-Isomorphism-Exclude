module

public import Isomorphism.LogSquared.RawRAM.Player
public import Isomorphism.LogSquared.TupleRAM.Origin
public import Isomorphism.LogSquared.LocalRAM.ComparisonInstalled

@[expose] public section

/-! # Late-stage services after installing the complete table replay -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
open GI.LogSquared.CoreRAM GI.Faithful.Layer GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.Tasks Track Bilateral

universe i
variable {main : GI.CFSG} {w u l a b m k : ℕ} {r : GI.Tables.Rates}
    (A C : Monomial)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required l ≤ w) (hu : Early.sources l w ≤ u)
    (hs : Hierarchy.comparisonWork r l w a k ≤ b)
    (hc : Hierarchy.comparisonCalls r l w ≤ m)

variable (S : ∀ d hd, Networks.{i} main (d := d) hd (Early.rules l w A C) w u l a b m)
    (P : Projections (Early.rules l w A C) w) (f : Responses) (e : ℕ)

def justAffine (d : ℕ) (L : AffineSpec) : Pass.Policy :=
  ⟨fun _ _ _ _ _ => False,Exit.accepts d,L⟩

def OriginServices : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Early.rules l w A C),
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule)
      (fee : β → ℕ) (pay : ∀ t, fee t ≤ Cost.workFee (y t).j k)
      (L : β → AffineSpec) (I : ∀ t, (N t).X.Job → Prop),
      Num Δ K ∧ Stack.Uniform Δ U ∧ RawPlay.Leaves Δ (fun t => justAffine (y t).d (L t)) ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt l), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Job.Late.Uses (N t) (h t) z
          (Job.Late.origin (x := y t) (fee t) r a main A C he hw hu (pay t) hs hc) ∧
        Job.Late.AffineSteps (N t) (h t) P f e z (I t) ∧
        Job.AffineLegs (N t) (h t) (E t) P f e z (L t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem origin_services (hf : ∀ d hd (v : Faithful.Input d), v.Good (f d hd v))
    (ports : OriginServices A C he hw hu hs hc S P f e) :
    ComparisonServices S P f e := by
  intro β Δ y hy h
  obtain ⟨E,K,U,fee,pay,L,I,hk,uniform,play,extra,legs,aux⟩ := ports y hy h
  let N := fun t => netAt S (y t) (h t)
  let D := fun t => Job.Late.origin (x := y t) (fee t) r a main A C he hw hu (pay t) hs hc
  have player : Pass.AffinePlayer Δ (fun t => justAffine (y t).d (L t)) :=
    RawPlay.player (d := fun t => (y t).d) hy.scale (fun _ => rfl) play
  refine ⟨E,K,U,D,L,I,hk,uniform,?_,player,extra,legs,aux⟩
  exact TablesRun.installed_tables A C a he hw hu fee pay hs hc N h E P f e hy hf

end GI.LogSquared.Wide.Wire
end
