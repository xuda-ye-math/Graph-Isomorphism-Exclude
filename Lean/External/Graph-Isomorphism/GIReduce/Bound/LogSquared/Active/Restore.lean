module

public import GIReduce.Bound.LogSquared.Active.Normalize

@[expose] public section

/-!
# Pulling the entire solution coset through the marked action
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

variable (a : Tables.Answer (Domain s O r t σ))

def restore : N.Raw :=
  a.map (pullCoset ((chart s O r t σ).rangeRestrict.comp (w.orbitMatrix s t).together)
    N.gens [] N.domain (chartDomain (Domain s O r t σ)))

def finish : N.Clipped :=
  let out := Dispatch.Result.leaf (extra := 0) (restore s O r t σ a) rfl
  ⟨(out.shorten N.π N.points N.faithful N.full).answer,
    fun _ => out.short N.π N.points N.faithful N.full⟩

theorem finish_eq :
    answers (finish s O r t σ a).data = answers (restore s O r t σ a) :=
  ((Dispatch.Result.leaf (extra := 0) (restore s O r t σ a) rfl).shorten
    N.π N.points N.faithful N.full).correct

theorem restore_length (n : ℕ) (ha : ∀ y, a = some y → y.generators.length ≤ n)
    (c : GeneratorCoset N.G) (hc : restore s O r t σ a = some c) :
    c.generators.length ≤ n + (N.gens.length +
      (degree s O r m + Fintype.card P) * (Fintype.card P + degree s O r m)) := by
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hc
  refine (pull_length _ _ _ N.domain (chartDomain (Domain s O r t σ)) y).trans ?_
  rw [Fintype.card_fin,List.length_nil,Nat.add_zero]
  exact Nat.add_le_add_right (ha y hy) _

variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)
    (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)

include hu hb in
theorem restore_exact (z : GeneratorCoset (Domain s O r t σ))
    (hz : allowed s O r t σ hσ u b = some z)
    (ha : (request s O r t σ z).Good (denote s O r t σ hs hn hσ) a) :
    answers (restore s O r t σ a) = x.solutions := by
  let S := w.orbitMatrix s t
  let D := w.orbitFactors s t hs hn
  let φ := chart s O r t σ
  have hp := ChartAnswer.exact_faithful S.together φ N.gens N.domain (chartDomain φ.range)
    (allowed s O r t σ hσ u b) (fun _ => a) D.denote (kernel s O r t σ hσ hs hn)
    N.generated (by
      intro y hy
      obtain rfl := Option.some.inj (hy.symm.trans hz)
      exact ha)
  have hd : chartDenote D.denote φ (kernel s O r t σ hσ hs hn).le ''
      answers (allowed s O r t σ hσ u b) = D.denote '' S.solutions :=
    S.denoted (Job.Seed.orbitRecovery s t σ hσ) u D (List.finRange _) b φ
      (kernel s O r t σ hσ hs hn).le hu List.mem_finRange hb
  rw [hd,hz] at hp
  exact hp.trans ((S.through D.denote fun _ hw =>
    D.denote_kernel.le.trans (D.silent_source hw)).trans (w.orbitMatrix_exact s t hs))

end GI.LogSquared.Affine.Marker
end
