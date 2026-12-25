module

public import GIReduce.Bound.LogSquared.Active.Chart
public import GIReduce.Bound.Ordinary.Nonprincipal.Step

@[expose] public section

/-!
# Exact denotation on the marked chart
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

abbrev Domain := (chart s O r t σ).range

include hσ in
theorem top : (chart s O r t σ).ker ≤ (w.orbitMatrix s t).outer.ker :=
  (chart_kernel s O r t σ hσ).le.trans (w.orbitChart_top s O t σ hσ)

include hσ in
theorem kernel : (chart s O r t σ).ker = (w.orbitFactors s t hs hn).denote.ker :=
  (chart_kernel s O r t σ hσ).trans (w.orbitChart_kernel s O t σ hσ hs hn)

def denote (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) (hσ : Function.Injective σ) :
    Domain s O r t σ →* (w.orbitFactors s t hs hn).Ambient :=
  chartDenote _ _ (kernel s O r t σ hσ hs hn).le

theorem bijective : Function.Bijective (denote s O r t σ hs hn hσ) := by
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [denote,chartDenote_ker,← kernel s O r t σ hσ hs hn,
      Subgroup.map_eq_bot_iff,MonoidHom.ker_rangeRestrict]
  intro y
  obtain ⟨u,rfl⟩ := (w.orbitFactors s t hs hn).denote_onto y
  exact ⟨(chart s O r t σ).rangeRestrict u,chartDenote_apply _ _ _ _⟩

end GI.LogSquared.Affine.Marker
end
