module

public import Isomorphism.LogSquared.LocalRAM.Sites

@[expose] public section

/-!
# Supplying the reached nodes of a compiled family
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

def netAt (x : Job) (h : Stair.Hard x.F x.hd c) : Job.Net.{i} x main c w u l a b m :=
  S x.d x.hd x.j x.F x.exact
    (x.F.mass_positive.mpr h.residual.1) h

def Scripts (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd c,
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (R U : β → Stack.Rule),
      Num Δ K ∧ Stack.Uniform Δ R ∧ Stack.Uniform Δ U ∧
      (∀ t, Job.OrdinaryScripts (N t) (h t) (E t) P f e (R t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

theorem nodes_of_scripts {P : Projections c w} {f : Responses}
    (hf : ∀ d h (v : Faithful.Input d), v.Good (f d h v)) (scripts : Scripts S P f e) :
    LocalNodes S P f e := by
  intro β Δ y hy h
  obtain ⟨E,K,R,U,hk,hr,hu,ord,aux⟩ := scripts y hy h
  let N := fun t => netAt S (y t) (h t)
  refine ⟨fun t => Job.encoding (N t) (h t) (E t),_,fun t => Stack.dispatch (R t) (U t),hy.initial,
    (hy.workspace_num l).add hk,Stack.Uniform.dispatch (R := R) (S := U) hr hu,?_⟩
  exact fun t => Job.at_nodes (N t) (h t) (E t) P f e hf (ord t) (aux t)

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (r : ℕ) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

theorem installed_scripts (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (responses (family S hc hp r) P e D) (k+1+1+1))
    (scripts : Scripts S P (responses (family S hc hp r) P e D) e) :
    Explicit.Uniform :=
  installed_nodes S hc hp r P e D proj port
    (nodes_of_scripts S (responses_good _ P e D) scripts)

end GI.LogSquared.Wide.Wire
end
