module

public import GIReduce.Bound.Ordinary.Nonprincipal.Restore

@[expose] public section

/-!
# A single preliminary dialogue after the top table

The recovery map sends an empty top reply directly to rejection.
For a successful top it asks one normalized question, restores the
old representative, and returns the compressed inverse image.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal]

open GI.Abelian.Types GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

variable (O : w.Orbit s) {Q : Type} [Group Q] (t : Projection (listGroup s) Q)
    {m : ℕ} (σ : Q →* Equiv.Perm (Fin m)) (hσ : Function.Injective σ)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)
    (R : w.OrbitService s O t σ)

def orbitStep : Query (@Request.Reply (w.OrbitDomain s O t σ)) N.Clipped :=
  match w.orbitAllowed s O t σ hσ u b with
  | none => .done N.reject
  | some z => (w.orbitOne s O t σ hσ z).bind fun a => .done (w.orbitFinish s O t σ a)

theorem orbitStep_trace :
    (w.orbitStep s O t σ hσ u b).requests R =
      ((w.orbitAllowed s O t σ hσ u b).map (w.orbitRebase s O t σ hσ)).toList := by
  unfold orbitStep
  cases w.orbitAllowed s O t σ hσ u b <;> rfl

theorem orbitStep_count :
    ((w.orbitStep s O t σ hσ u b).requests R).length ≤ 1 := by
  rw [w.orbitStep_trace]
  cases w.orbitAllowed s O t σ hσ u b <;> simp

theorem orbitStep_empty :
    (w.orbitStep s O t σ hσ u none).requests R = [] := rfl

noncomputable def orbitListBound (m : ℕ) :=
  m^2 + (w.orbitLayer s).count *
    (Nat.card P * Nat.card P + (m+Fintype.card P)*(Fintype.card P+m))

theorem orbitStep_sizes
    (hu : ∀ i j a, u i j = some a → a.generators.length ≤ Nat.card P * Nat.card P)
    (hb : ∀ a, b = some a → a.generators.length ≤ m^2)
    (a : Request (w.OrbitDomain s O t σ)) (ha : a ∈ (w.orbitStep s O t σ hσ u b).requests R) :
    let n := w.orbitChartDegree s O m
    a.first.length ≤ w.orbitListBound s m + (N.gens.length + (m+n)*(n+m)) ∧
      a.second.generators.length ≤ w.orbitListBound s m := by
  rw [w.orbitStep_trace,Option.mem_toList] at ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨h₁,h₂⟩ := w.orbitRebase_length s O t σ hσ z
  have he := w.orbitAllowed_short s O t σ hσ u hu b hb z hz
  exact ⟨h₁.trans (Nat.add_le_add_right he _),h₂.le.trans he⟩

variable (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)

include hu hb

theorem orbitStep_direct (a : Request (w.OrbitDomain s O t σ))
    (ha : a ∈ (w.orbitStep s O t σ hσ u b).requests R) :
    let D := w.orbitFactors s t hs hn
    a.Normalized (w.orbitDenote s O t σ hs hn hσ) D.top D.product := by
  rw [w.orbitStep_trace,Option.mem_toList] at ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact w.orbitRebase_direct s O t σ hσ hs hn u b hu hb z hz

theorem orbitStep_correct
    (hR : ∀ a ∈ (w.orbitStep s O t σ hσ u b).requests R,
      a.Good (w.orbitDenote s O t σ hs hn hσ) (R a)) :
    x.Good ((w.orbitStep s O t σ hσ u b).run R).data := by
  refine ⟨?_,Frame.Clipped.short _⟩
  unfold orbitStep
  cases hz : w.orbitAllowed s O t σ hσ u b with
  | none => exact (w.orbitAllowed_empty s O t σ hσ hs u b hu hb hz).symm
  | some z =>
    have ha := w.orbitOne_correct s O t σ hσ hs hn u b hu hb z hz R (hR _ (by
      rw [w.orbitStep_trace,hz]
      exact List.mem_cons_self))
    rw [Query.run_bind,Query.run,w.orbitFinish_eq]
    exact w.orbitReturn_exact s O t σ hσ hs hn _ u b hu hb z hz ha

end GI.Vector.Affine.Job.Seed
