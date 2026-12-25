module

public import GIReduce.Bound.LogSquared.Active.Step
public import GIReduce.Bound.Ordinary.Linked.Answer

@[expose] public section

/-!
# Recovery from a single clipped answer on the marked domain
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

open GI.Faithful
variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)

def next := (allowed s O r t σ hσ u b).map (rebase s O r t σ hσ)

def ready (a : Request (Domain s O r t σ)) : Prop :=
  let D := w.orbitFactors s t hs hn
  a.Normalized (denote s O r t σ hs hn hσ) D.top D.product

def good (a : Request (Domain s O r t σ)) (v : a.Reply) : Prop :=
  ready s O r t σ hσ hs hn a →
    a.Good (denote s O r t σ hs hn hσ) v ∧ Tables.Compact (degree s O r m) v

def recover (v : Tables.Answer (Domain s O r t σ)) :=
  ((step s O r t σ hσ u b).run (fun _ => Linked.Input.clip (degree s O r m) v)).data

theorem recover_good (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)
    (v : Tables.Answer (Domain s O r t σ))
    (hv : ∀ a, next s O r t σ hσ u b = some a → good s O r t σ hσ hs hn a v) :
    x.Good (recover s O r t σ hσ u b v) := by
  let R : Service s O r t σ := fun _ => Linked.Input.clip (degree s O r m) v
  apply step_correct s O r t σ hσ hs hn u b R hu hb
  intro a ha
  have hd := step_direct s O r t σ hσ hs hn u b R hu hb a ha
  rw [step_trace,Option.mem_toList] at ha
  obtain ⟨h,hc⟩ := hv a ha hd
  change a.Good _ (Linked.Input.clip _ v)
  rwa [Linked.Input.clip_eq _ hc]

end GI.LogSquared.Affine.Marker
end
