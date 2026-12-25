module

public import GIReduce.Bound.Ordinary.Nonprincipal.Normalize
public import GIReduce.Abelian.Types.FaithfulChart

@[expose] public section

/-!
# Returning the full affine coset

The synchronized chart has precisely the kernel of its denotation.
An empty list therefore suffices for the invisible chart generators
in the paired sift back to the original cover. The final compression
bounds the output for every reply.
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

variable (a : Tables.Answer (w.OrbitDomain s O t σ))

def orbitReturn : N.Raw :=
  a.map (pullCoset ((w.orbitChart s O t σ).rangeRestrict.comp (w.orbitMatrix s t).together)
    N.gens [] N.domain (chartDomain (w.OrbitDomain s O t σ)))

def orbitFinish : N.Clipped :=
  let r := Dispatch.Result.leaf (extra := 0) (w.orbitReturn s O t σ a) rfl
  ⟨(r.shorten N.π N.points N.faithful N.full).answer,
    fun _ => r.short N.π N.points N.faithful N.full⟩

theorem orbitFinish_eq :
    answers (w.orbitFinish s O t σ a).data = answers (w.orbitReturn s O t σ a) :=
  ((Dispatch.Result.leaf (extra := 0) (w.orbitReturn s O t σ a) rfl).shorten
    N.π N.points N.faithful N.full).correct

theorem orbitReturn_length (n : ℕ) (ha : ∀ y, a = some y → y.generators.length ≤ n)
    (c : GeneratorCoset N.G) (hc : w.orbitReturn s O t σ a = some c) :
    c.generators.length ≤ n + (N.gens.length +
      (w.orbitChartDegree s O m + Fintype.card P) * (Fintype.card P + w.orbitChartDegree s O m)) := by
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hc
  refine (pull_length _ _ _ N.domain (chartDomain (w.OrbitDomain s O t σ)) y).trans ?_
  rw [Fintype.card_fin,List.length_nil,Nat.add_zero]
  exact Nat.add_le_add_right (ha y hy) _

variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)
    (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)

include hu hb in
theorem orbitReturn_exact (z : GeneratorCoset (w.OrbitDomain s O t σ))
    (hz : w.orbitAllowed s O t σ hσ u b = some z)
    (ha : (w.orbitRequest s O t σ z).Good (w.orbitDenote s O t σ hs hn hσ) a) :
    answers (w.orbitReturn s O t σ a) = x.solutions := by
  let S := w.orbitMatrix s t
  let D := w.orbitFactors s t hs hn
  let φ := w.orbitChart s O t σ
  have hp := ChartAnswer.exact_faithful S.together φ N.gens N.domain (chartDomain φ.range)
    (w.orbitAllowed s O t σ hσ u b) (fun _ => a) D.denote (w.orbitChart_kernel s O t σ hσ hs hn)
    N.generated (by
      intro y hy
      obtain rfl := Option.some.inj (hy.symm.trans hz)
      exact ha)
  have hd : chartDenote D.denote φ (w.orbitChart_kernel s O t σ hσ hs hn).le ''
      answers (w.orbitAllowed s O t σ hσ u b) = D.denote '' S.solutions :=
    S.denoted (orbitRecovery s t σ hσ) u D (List.finRange _) b φ
      (w.orbitChart_kernel s O t σ hσ hs hn).le hu List.mem_finRange hb
  rw [hd,hz] at hp
  exact hp.trans ((S.through D.denote fun _ hw =>
    D.denote_kernel.le.trans (D.silent_source hw)).trans (w.orbitMatrix_exact s t hs))

end GI.Vector.Affine.Job.Seed
