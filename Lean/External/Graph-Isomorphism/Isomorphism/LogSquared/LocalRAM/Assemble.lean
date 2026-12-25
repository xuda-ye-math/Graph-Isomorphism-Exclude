module

public import Isomorphism.LogSquared.LocalRAM.Players

@[expose] public section

/-!
# Installing the local players in the mixed stack

The providers for ordinary and auxiliary nodes use one encoding of
children, one external service and the same context of root inputs.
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

open GI.Quartic.OrdinaryRAM (Reach)


open GI.Quartic.OrdinaryRAM (AuxWire)


def Players (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd c,
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule) (B : β → Pass.Policy),
      Num Δ K ∧ Stack.Uniform Δ U ∧
      Pass.RowPlayer Δ B ∧ Pass.UpperPlayer Δ B ∧ Pass.AffinePlayer Δ B ∧
      (∀ t, Job.Frames (N t) (h t) P f e) ∧
      (∀ t, Job.Realized (N t) (h t) (E t) P f e (Job.policyAt N h P f e B t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem scripts_of_players {P : Projections c w} {f : Responses}
    (hf : ∀ d h (v : Faithful.Input d), v.Good (f d h v)) (ports : Players S P f e) :
    Scripts S P f e := by
  intro β Δ y hy h
  obtain ⟨E,K,U,B,hk,hu,rows,up,aff,frames,real,aux⟩ := ports y hy h
  let N := fun t => netAt S (y t) (h t)
  refine ⟨E,K,fun t => Job.localRule (N t) (h t) P f e (Job.policyAt N h P f e B t),U,hk,
    Job.uniform_players N h P f e B hf rows up aff hy frames,hu,?_,aux⟩
  exact fun t => Job.ordinary_of_legs (N t) (h t) (E t) P f e _ (real t)

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (r : ℕ) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

theorem installed_players (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (responses (family S hc hp r) P e D) (k+1+1+1))
    (ports : Players S P (responses (family S hc hp r) P e D) e) :
    Explicit.Uniform :=
  installed_scripts S hc hp r P e D proj port
    (scripts_of_players S (responses_good _ P e D) ports)

end GI.LogSquared.Wide.Wire
end
