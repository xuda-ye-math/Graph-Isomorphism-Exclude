module

public import Isomorphism.LogSquared.LocalRAM.RowLegs
public import Isomorphism.LogSquared.LocalRAM.BranchesInstalled

@[expose] public section

/-!
# Installation with the row restoration code fixed

The network still has to supply its actual seeds and its visible row
data. The same machine plays the short row and the two long rows.
No extra call or table of precomputed subanswers is an input.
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

open Bilateral

def SeedServices (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd c,
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule)
      (R : β → Seeds) (A : β → AffineSpec) (I : ∀ t, (N t).X.Job → Prop),
      Num Δ K ∧ Stack.Uniform Δ U ∧ Reader main Δ y R ∧
      Pass.AffinePlayer Δ (fun t => (R t).policy main (y t).d (A t)) ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt l), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Job.InnerSteps (N t) (h t) P f e z (I t) ∧
        Job.SeedLegs (N t) (h t) (E t) P f e z (R t) ∧
        Job.AffineLegs (N t) (h t) (E t) P f e z (A t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem inner_of_seeds {P : Projections c w} {f : Responses}
    (hf : ∀ d h (v : Faithful.Input d), v.Good (f d h v)) (seeds : SeedServices S P f e) :
    InnerServices S P f e := by
  intro β Δ y hy h
  obtain ⟨E,K,U,R,A,I,hk,hu,read,aff,step,body,aux⟩ := seeds y hy h
  let N := fun t => netAt S (y t) (h t)
  refine ⟨E,K,U,fun t => (R t).policy main (y t).d (A t),I,hk,hu,
    fun _ => rfl,read.player hy A,aff,step,?_,aux⟩
  intro t z hz hp
  obtain ⟨keep,seed,actions⟩ := body t z hz hp
  exact ⟨keep,Job.legs_of_seeds (N t) (h t) (E t) P f e z (R t) (A t) hf seed actions⟩

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (r : ℕ) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

theorem installed_seeds (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (responses (family S hc hp r) P e D) (k+1+1+1))
    (ports : SeedServices S P (responses (family S hc hp r) P e D) e) :
    Explicit.Uniform :=
  installed_inner S hc hp r P e D proj port
    (inner_of_seeds S (responses_good _ P e D) ports)

end GI.LogSquared.Wide.Wire
end
