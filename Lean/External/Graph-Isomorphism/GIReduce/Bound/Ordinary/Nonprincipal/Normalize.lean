module

public import GIReduce.Bound.Ordinary.Nonprincipal.Direct
public import GIReduce.Abelian.Types.Normalized
public import GITheory.Abelian.Types.RowsGenerators

@[expose] public section

/-!
# Normalizing the direct nonprincipal request

The computed top homomorphism on the chart uses one simultaneous
generator list and independent copies of the top kernel generators.
Restrict both sides to the successful top values and remove the top
of the representative before asking for the intersection.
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

def orbitGenerators :=
  (w.orbitMatrix s t).generators (List.finRange _) N.gens (asMembers (listGroup s) s rfl)

theorem orbitGenerators_eq : listGroup (w.orbitGenerators s t) = ⊤ :=
  (w.orbitMatrix s t).generated _ _ _ List.mem_finRange N.generated (asMembers_generated _ _ _)

theorem orbitGenerators_length : (w.orbitGenerators s t).length =
    N.gens.length + (w.orbitLayer s).count * s.length := by
  rw [orbitGenerators,Projection.Rows.generators_length,List.length_finRange,
    asMembers,List.length_map,List.length_attach]

include hσ in
theorem orbitChart_top : (w.orbitChart s O t σ).ker ≤ (w.orbitMatrix s t).outer.ker :=
  fun z hz => ((w.orbitChart_iff s O t σ hσ z).mp hz).1

abbrev OrbitService := ∀ a : Request (w.OrbitDomain s O t σ), a.Reply

def orbitOne (z : GeneratorCoset (w.OrbitDomain s O t σ)) :=
  ChartAnswer.dialogue (w.orbitMatrix s t).outer (w.orbitChart s O t σ)
    (w.orbitChart_top s O t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    (w.orbitRequest s O t σ z)

def orbitRebase (z : GeneratorCoset (w.OrbitDomain s O t σ)) :=
  (w.orbitRequest s O t σ z).rebase _ (ChartAnswer.lifts (w.orbitMatrix s t).outer
    (w.orbitChart s O t σ) (w.orbitChart_top s O t σ hσ) (w.orbitGenerators s t)
    (w.orbitGenerators_eq s t) σ hσ (w.orbitRequest s O t σ z))

theorem orbitOne_request (z : GeneratorCoset (w.OrbitDomain s O t σ))
    (R : w.OrbitService s O t σ) :
    (w.orbitOne s O t σ hσ z).requests R = [w.orbitRebase s O t σ hσ z] := rfl

theorem orbitRebase_length (z : GeneratorCoset (w.OrbitDomain s O t σ)) :
    let a := w.orbitRebase s O t σ hσ z
    let n := w.orbitChartDegree s O m
    a.first.length ≤ z.generators.length + (N.gens.length + (m+n)*(n+m)) ∧
      a.second.generators.length = z.generators.length := by
  have h := ChartAnswer.first_length (w.orbitMatrix s t).outer (w.orbitChart s O t σ)
    (w.orbitChart_top s O t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    (fun _ => none) (w.orbitRequest s O t σ z) (w.orbitRebase s O t σ hσ z) List.mem_cons_self
  rw [show (w.orbitRequest s O t σ z).first.length = N.gens.length from List.length_map _] at h
  exact h

variable (u : w.Orbit s → w.Orbit s → N.Raw) (b : Tables.Answer Q)
    (hu : (w.orbitMatrix s t).Exact u)
    (hb : answers b = Matches (w.orbitTop s t) (w.orbitMatrix s t).projected)
    (z : GeneratorCoset (w.OrbitDomain s O t σ)) (hz : w.orbitAllowed s O t σ hσ u b = some z)

include hu hb hz

theorem orbitRebase_direct :
    let D := w.orbitFactors s t hs hn
    (w.orbitRebase s O t σ hσ z).Normalized (w.orbitDenote s O t σ hs hn hσ) D.top D.product := by
  obtain ⟨h₁,h₂,h₃⟩ := w.orbitRequest_input s O t σ hσ hs hn u b hu hb z hz
  let D := w.orbitFactors s t hs hn
  exact ChartAnswer.normalized (w.orbitMatrix s t).outer (w.orbitChart s O t σ)
    (w.orbitChart_top s O t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    (fun _ => none) D.denote (w.orbitChart_kernel s O t σ hσ hs hn).le
    D.top rfl D.product (w.orbitRequest s O t σ z) h₁ h₂ h₃ _ List.mem_cons_self

theorem orbitOne_correct (R : w.OrbitService s O t σ)
    (hR : let a := w.orbitRebase s O t σ hσ z
          a.Good (w.orbitDenote s O t σ hs hn hσ) (R a)) :
    (w.orbitRequest s O t σ z).Good (w.orbitDenote s O t σ hs hn hσ)
      ((w.orbitOne s O t σ hσ z).run R) := by
  obtain ⟨h₁,h₂,h₃⟩ := w.orbitRequest_input s O t σ hσ hs hn u b hu hb z hz
  let D := w.orbitFactors s t hs hn
  refine ChartAnswer.run_eq (w.orbitMatrix s t).outer (w.orbitChart s O t σ)
    (w.orbitChart_top s O t σ hσ) (w.orbitGenerators s t) (w.orbitGenerators_eq s t) σ hσ
    R D.denote (w.orbitChart_kernel s O t σ hσ hs hn).le D.top rfl D.product
    (w.orbitRequest s O t σ z) h₁ h₂ h₃ ?_
  intro a ha _
  change a ∈ (w.orbitOne s O t σ hσ z).requests R at ha
  rw [w.orbitOne_request,List.mem_singleton] at ha
  exact ha.symm ▸ hR

end GI.Vector.Affine.Job.Seed
