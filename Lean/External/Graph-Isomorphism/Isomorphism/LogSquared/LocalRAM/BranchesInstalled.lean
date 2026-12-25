module

public import Isomorphism.LogSquared.LocalRAM.PathSteps
public import Isomorphism.LogSquared.LocalRAM.Assemble

@[expose] public section

/-!
# Installing the concrete upper and restoration procedures

The same auxiliary invariant serves both directions of the mixed
recursion. The remaining script obligations are imposed only on
reached frames that have already inherited their pointwise lifts.
-/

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
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

open GI.Faithful.Layer
universe i

variable {main : GI.CFSG} {p u l a b m : ℕ}
    (S : ∀ d hd, Networks.{i} main (d := d) hd c w u l a b m)

open GI.Quartic.OrdinaryRAM (AuxWire)



def InnerServices (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd c,
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule) (B : β → Pass.Policy)
      (I : ∀ t, (N t).X.Job → Prop),
      Num Δ K ∧ Stack.Uniform Δ U ∧
      (∀ t, (B t).upper = Exit.accepts (y t).d) ∧ Pass.RowPlayer Δ B ∧ Pass.AffinePlayer Δ B ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt l), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Job.InnerSteps (N t) (h t) P f e z (I t) ∧ Job.ResidualLegs (N t) (h t) (E t) P f e z (B t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem players_of_inner {P : Projections c w} {f : Responses}
    (hf : ∀ d h (v : Faithful.Input d), v.Good (f d h v)) (inner : InnerServices S P f e) :
    Players S P f e := by
  intro β Δ y hy h
  obtain ⟨E,K,U,B,I,hk,hu,he,rows,aff,step,body,aux⟩ := inner y hy h
  let N := fun t => netAt S (y t) (h t)
  have frames (t) := Job.frames_of_inner (N t) (h t) P f e (I t)
    (fun z hz hp => (body t z hz hp).1) (step t)
  refine ⟨E,K,U,B,hk,hu,rows,Exit.upper hy he,aff,frames,?_,aux⟩
  exact fun t => Job.realized_of_residual (N t) (h t) (E t) P f e (B t) hf (he t)
    (fun z hz => (body t z hz (frames t z hz)).2)

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (r : ℕ) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

theorem installed_inner (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (responses (family S hc hp r) P e D) (k+1+1+1))
    (ports : InnerServices S P (responses (family S hc hp r) P e D) e) :
    Explicit.Uniform :=
  installed_players S hc hp r P e D proj port
    (players_of_inner S (responses_good _ P e D) ports)

end GI.LogSquared.Wide.Wire
end
