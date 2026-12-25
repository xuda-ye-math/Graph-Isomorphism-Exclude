module

public import GIReduce.Bound.LogSquared.Active.Restore

@[expose] public section

/-!
# At most one preliminary request per nonprincipal equation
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

variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)
    (R : Service s O r t σ)

def step : Query (@Request.Reply (Domain s O r t σ)) N.Clipped :=
  match allowed s O r t σ hσ u b with
  | none => .done N.reject
  | some z => (one s O r t σ hσ z).bind fun a => .done (finish s O r t σ a)

theorem step_trace :
    (step s O r t σ hσ u b).requests R =
      ((allowed s O r t σ hσ u b).map (rebase s O r t σ hσ)).toList := by
  unfold step
  cases allowed s O r t σ hσ u b <;> rfl

theorem step_count :
    ((step s O r t σ hσ u b).requests R).length ≤ 1 := by
  rw [step_trace]
  cases allowed s O r t σ hσ u b <;> simp

theorem step_empty :
    (step s O r t σ hσ u none).requests R = [] := rfl

theorem step_sizes
    (hu : ∀ i j a, u i j = some a → a.generators.length ≤ Nat.card P * Nat.card P)
    (hb : ∀ a, b = some a → a.generators.length ≤ m^2)
    (a : Request (Domain s O r t σ)) (ha : a ∈ (step s O r t σ hσ u b).requests R) :
    let n := degree s O r m
    a.first.length ≤ w.orbitListBound s m + (N.gens.length + (m+n)*(n+m)) ∧
      a.second.generators.length ≤ w.orbitListBound s m := by
  rw [step_trace,Option.mem_toList] at ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨h₁,h₂⟩ := rebase_length s O r t σ hσ z
  have he := allowed_short s O r t σ hσ u hu b hb z hz
  exact ⟨h₁.trans (Nat.add_le_add_right he _),h₂.le.trans he⟩

variable (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)

include hu hb

theorem step_direct (a : Request (Domain s O r t σ))
    (ha : a ∈ (step s O r t σ hσ u b).requests R) :
    let D := w.orbitFactors s t hs hn
    a.Normalized (denote s O r t σ hs hn hσ) D.top D.product := by
  rw [step_trace,Option.mem_toList] at ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact rebase_direct s O r t σ hσ hs hn u b hu hb z hz

theorem step_correct
    (hR : ∀ a ∈ (step s O r t σ hσ u b).requests R,
      a.Good (denote s O r t σ hs hn hσ) (R a)) :
    x.Good ((step s O r t σ hσ u b).run R).data := by
  refine ⟨?_,Frame.Clipped.short _⟩
  unfold step
  cases hz : allowed s O r t σ hσ u b with
  | none => exact (allowed_empty s O r t σ hσ hs u b hu hb hz).symm
  | some z =>
    have ha := one_correct s O r t σ hσ hs hn u b hu hb z hz R (hR _ (by
      rw [step_trace,hz]
      exact List.mem_cons_self))
    rw [Query.run_bind,Query.run,finish_eq]
    exact restore_exact s O r t σ hσ hs hn _ u b hu hb z hz ha

end GI.LogSquared.Affine.Marker
end
