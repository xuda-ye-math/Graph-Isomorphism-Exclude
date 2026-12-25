module

public import GIReduce.Bound.LogSquared.Active.Image

@[expose] public section

/-!
# Projecting a successful table to the smaller chart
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

def request (z : GeneratorCoset (Domain s O r t σ)) :=
  chartRequest (w.orbitMatrix s t).together (chart s O r t σ) N.gens z

def allowed (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q) :
    Tables.Answer (Domain s O r t σ) :=
  (w.orbitMatrix s t).allowed (Job.Seed.orbitRecovery s t σ hσ) u (List.finRange _) b
    (chart s O r t σ).rangeRestrict

theorem allowed_short (u : w.Orbit s → w.Orbit s → N.Raw)
    (hu : ∀ i j a, u i j = some a → a.generators.length ≤ Nat.card P * Nat.card P)
    (b : Tables.Answer Q) (hb : ∀ a, b = some a → a.generators.length ≤ m^2)
    (z : GeneratorCoset (Domain s O r t σ)) (hz : allowed s O r t σ hσ u b = some z) :
    z.generators.length ≤ m^2 + (w.orbitLayer s).count *
        (Nat.card P * Nat.card P + (m+Fintype.card P)*(Fintype.card P+m)) := by
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project,List.length_map]
  have h := (w.orbitMatrix s t).answer_length (Job.Seed.orbitRecovery s t σ hσ) u
    (List.finRange _) b _ _ hu hb y hy
  rw [List.length_finRange] at h
  exact h

variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)
    (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)

include hu hb

include hs in
theorem allowed_empty (he : allowed s O r t σ hσ u b = none) :
    x.solutions = ∅ := by
  have ht := (w.orbitMatrix s t).answer_eq (Job.Seed.orbitRecovery s t σ hσ) u (List.finRange _) b
    hu List.mem_finRange hb
  have hz := Option.map_eq_none_iff.mp he
  rw [hz] at ht
  rw [← w.orbit_pullback s t hs,← ht]
  rfl

variable (z : GeneratorCoset (Domain s O r t σ)) (hz : allowed s O r t σ hσ u b = some z)
include hz

theorem request_input :
    let D := w.orbitFactors s t hs hn
    let q := denote s O r t σ hs hn hσ
    let a := request s O r t σ z
    Covers D.top D.product (a.left.map q) ∧ Independent D.top D.product (a.right.map q) ∧
      a.left.map (D.top.comp q) = ⊤ :=
  (w.orbitMatrix s t).request_input (Job.Seed.orbitRecovery s t σ hσ) u (w.orbitFactors s t hs hn)
    (List.finRange _) b (chart s O r t σ) (kernel s O r t σ hσ hs hn).le
    hu List.mem_finRange hb N.gens N.generated z hz

end GI.LogSquared.Affine.Marker
end
