module

public import Isomorphism.First.Enumeration.Nonprincipal
public import Isomorphism.SingleExponential.Ordinary.Render
public import Isomorphism.SingleExponential.Ordinary.Timing

@[expose] public section

/-!
# Rendering the nonprincipal table chosen by the solver

Both consumers see the original row order, the supplied generators
and the actual table entries. The relative consumer needs no bound
on the full cover. A bound for that group enters only when converting
a display into an ordinary packet.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed.Input

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.Quartic.OrdinaryRAM (Timing)
open scoped GI.Quartic.OrdinaryRAM.Timing

variable {machineTime : ℕ → ℕ} [timing : Timing machineTime]
    {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (main : GI.CFSG.Factors) (hd : Num Γ d) (hD : ∀ a, 5 ≤ d a)
    (hw : Num Γ (fun a => Timing.work (d a)))

include h hx main hd hD hw

theorem selectedRendered :
    Terminal.Rendered Γ u (fun a => (M a).gens)
      (fun a => (w a).selectedTable (hs a) (ho a)) := by
  unfold Timing.work at hw
  unfold Timing.policy
  cases e : timing.method with
  | direct =>
    rw [e] at hw
    refine ⟨h.rows,h.outerGenerators,?_⟩
    intro β Δ t r ht i j hi hj
    exact (h.pull t r ht).enumerationCell (hx.pull t r ht)
      (fun z => hs (t z)) (fun z => ho (t z)) main (hw.pull t r ht) i j hi hj
  | chart factors aux valid =>
    rw [e] at hw
    exact h.ordinaryRendered hx (fun _ => factors.aut) hs ho aux valid hd hD hw

theorem selectedPacket (hg : ∀ a, GammaHat (d a) (M a).G) :
    Word Γ (fun a =>
      (((w a).selectedTable (hs a) (ho a)).packet ((M a).available (hg a))).encode) :=
  ((h.selectedRendered hx hs ho main hd hD hw).display h.degree h.perms).congr
    fun a => congrArg Tables.Packet.encode (Terminal.display_eq (h.view a).some (hg a) _)

end GI.RAM.First.Quartic.Inflation.Affine.Seed.Input
