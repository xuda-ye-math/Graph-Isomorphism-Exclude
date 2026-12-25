module

public import Isomorphism.LogSquared.LocalRAM.ComparisonDesign
public import Isomorphism.LogSquared.LocalRAM.SeedsInstalled

@[expose] public section

/-! # Installation with both comparison programs fixed -/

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

def ComparisonServices (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd c,
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule)
      (B : ∀ t, Job.Late.Design (y t) c w u l a b m) (A : β → AffineSpec) (I : ∀ t, (N t).X.Job → Prop),
      Num Δ K ∧ Stack.Uniform Δ U ∧ Sweep.TablesPlay Δ (fun t => (Job.Late.desk (N t) (h t) (E t) P f e (B t)).port) ∧
      Pass.AffinePlayer Δ (fun t => ((Job.Late.desk (N t) (h t) (E t) P f e (B t)).requests main).policy main (y t).d (A t)) ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt l), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Job.Late.Uses (N t) (h t) z (B t) ∧
        Job.Late.AffineSteps (N t) (h t) P f e z (I t) ∧
        Job.AffineLegs (N t) (h t) (E t) P f e z (A t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))


theorem seeds_of_comparison {P : Projections c w} {f : Responses}
    (hf : ∀ d h (v : Faithful.Input d), v.Good (f d h v))
    (services : ComparisonServices S P f e) : SeedServices S P f e := by
  intro β Δ y hy h
  obtain ⟨E,K,U,B,A,I,hk,hu,tables,aff,step,body,aux⟩ := services y hy h
  let N := fun t => netAt S (y t) (h t)
  let C := fun t => Job.Late.desk (N t) (h t) (E t) P f e (B t)
  refine ⟨E,K,U,fun t => (C t).requests main,A,I,hk,hu,
    Sweep.Station.rows main C hy tables (fun _ q => Job.supply_good hf q),aff,step,?_,aux⟩
  intro t z hz hp
  obtain ⟨link,keep,actions⟩ := body t z hz hp
  obtain ⟨inner,seed⟩ :=
    Job.Late.row_legs (N t) (h t) (E t) P f e z (I t) (B t) link hf keep
  exact ⟨inner,seed,actions⟩

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (r : ℕ) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

theorem installed_comparisons (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (responses (family S hc hp r) P e D) (k+1+1+1))
    (ports : ComparisonServices S P (responses (family S hc hp r) P e D) e) :
    Explicit.Uniform :=
  installed_seeds S hc hp r P e D proj port
    (seeds_of_comparison S (responses_good _ P e D) ports)

end GI.LogSquared.Wide.Wire
end
