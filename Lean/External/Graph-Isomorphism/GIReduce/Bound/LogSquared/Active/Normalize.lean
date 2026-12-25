module

public import GIReduce.Bound.LogSquared.Active.Allowed

@[expose] public section

/-!
# Normalized preliminary input and list sizes on the marked domain
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (r : Marker w (w.orbitRep s O))
open GI.Abelian.Types
variable {Q : Type} [Group Q] (t : Projection (listGroup s) Q)

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport
variable {m : ℕ} (σ : Q →* Equiv.Perm (Fin m)) (hσ : Function.Injective σ)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

abbrev Service := ∀ a : Request (Domain s O r t σ), a.Reply

def one (z : GeneratorCoset (Domain s O r t σ)) :=
  ChartAnswer.dialogue (w.orbitMatrix s t).outer (chart s O r t σ)
    (top s O r t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    (request s O r t σ z)

def rebase (z : GeneratorCoset (Domain s O r t σ)) :=
  (request s O r t σ z).rebase _ (ChartAnswer.lifts (w.orbitMatrix s t).outer
    (chart s O r t σ) (top s O r t σ hσ) (w.orbitGenerators s t)
    (w.orbitGenerators_eq s t) σ hσ (request s O r t σ z))

theorem one_request (z : GeneratorCoset (Domain s O r t σ))
    (R : Service s O r t σ) :
    (one s O r t σ hσ z).requests R = [rebase s O r t σ hσ z] := rfl

theorem rebase_length (z : GeneratorCoset (Domain s O r t σ)) :
    let a := rebase s O r t σ hσ z
    let n := degree s O r m
    a.first.length ≤ z.generators.length + (N.gens.length + (m+n)*(n+m)) ∧
      a.second.generators.length = z.generators.length := by
  have h := ChartAnswer.first_length (w.orbitMatrix s t).outer (chart s O r t σ)
    (top s O r t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    (fun _ => none) (request s O r t σ z) (rebase s O r t σ hσ z) List.mem_cons_self
  rw [show (request s O r t σ z).first.length = N.gens.length from List.length_map _] at h
  exact h

variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)
    (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)
    (z : GeneratorCoset (Domain s O r t σ)) (hz : allowed s O r t σ hσ u b = some z)

include hu hb hz

theorem rebase_direct :
    let D := w.orbitFactors s t hs hn
    (rebase s O r t σ hσ z).Normalized (denote s O r t σ hs hn hσ) D.top D.product := by
  obtain ⟨h₁,h₂,h₃⟩ := request_input s O r t σ hσ hs hn u b hu hb z hz
  let D := w.orbitFactors s t hs hn
  exact ChartAnswer.normalized (w.orbitMatrix s t).outer (chart s O r t σ)
    (top s O r t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    (fun _ => none) D.denote (kernel s O r t σ hσ hs hn).le
    D.top rfl D.product (request s O r t σ z) h₁ h₂ h₃ _ List.mem_cons_self

theorem one_correct (R : Service s O r t σ)
    (hR : let a := rebase s O r t σ hσ z
          a.Good (denote s O r t σ hs hn hσ) (R a)) :
    (request s O r t σ z).Good (denote s O r t σ hs hn hσ)
      ((one s O r t σ hσ z).run R) := by
  obtain ⟨h₁,h₂,h₃⟩ := request_input s O r t σ hσ hs hn u b hu hb z hz
  let D := w.orbitFactors s t hs hn
  refine ChartAnswer.run_eq (w.orbitMatrix s t).outer (chart s O r t σ)
    (top s O r t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    R D.denote (kernel s O r t σ hσ hs hn).le D.top rfl D.product
    (request s O r t σ z) h₁ h₂ h₃ ?_
  intro a ha _
  change a ∈ (one s O r t σ hσ z).requests R at ha
  rw [one_request,List.mem_singleton] at ha
  exact ha.symm ▸ hR

end GI.LogSquared.Affine.Marker
end
