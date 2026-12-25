module

public import Isomorphism.LogSquared.LinkRAM.Residual

@[expose] public section

/-! # Origin services with only the four leaf programs and live residual traces -/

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

variable {v aa bb p : ℕ} (D : Job.Link.Solver v)
    (price : ∀ d, GI.LogSquared.Affine.Priced (D d) aa bb)
    (hr : Equations.exponent l aa bb p ≤ b) (hl : 0 < l)

def Routed : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Early.rules l w A C),
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule)
      (fee : β → ℕ) (pay : ∀ t, fee t ≤ Cost.workFee (y t).j k)
      (rest : β → Bits) (R : β → Job.Link.Residual v) (I : ∀ t, (N t).X.Job → Prop),
      Num Δ K ∧ Stack.Uniform Δ U ∧ Word Δ rest ∧ Job.Link.Programs (fun t => (y t).d) D R rest ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt l), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        let go := Job.ordinaryCalls (N t) (h t) z
        ∃ next : Equations.Both z go (y t).hd v (Cost.workFee (y t).j p) (Cost.limit (y t).j m),
          Job.pending (N t) (h t) z = Equations.pending (fee t) r a main z A C he hw hu
            (pay t) go (y t).hd hl (D (y t).d) (price _) hs hc hr next ∧
          Job.Link.Needed (N t) (h t) (E t) P f e z (I t) next (R t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem routed (ports : Routed A C he hw hu hs hc S P f e D price hr hl) :
    OriginServices A C he hw hu hs hc S P f e := by
  intro β Δ y hy h
  obtain ⟨E,K,U,fee,pay,rest,R,I,hk,uniform,read,prog,extra,body,aux⟩ := ports y hy h
  let L := fun t => Job.Link.policy (y t).d D (R t)
  refine ⟨E,K,U,fee,pay,L,I,hk,uniform,prog.leaves hy.scale read,extra,?_,aux⟩
  intro t z live pointwise
  obtain ⟨next,eq,needed⟩ := body t z live pointwise
  have sites := Job.Link.sites (netAt S (y t) (h t)) (h t) (E t) P f e z (I t) D next (R t) needed
  exact Job.Link.linked (fee t) r A C he hw hu (pay t) hs hc (netAt S (y t) (h t))
    (h t) z hl (D (y t).d) (price _) hr next (E t) P f e (I t) (L t) eq sites

end GI.LogSquared.Wide.Wire
end
