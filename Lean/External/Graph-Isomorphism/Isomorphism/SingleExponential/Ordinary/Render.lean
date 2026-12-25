module

public import Isomorphism.SingleExponential.Ordinary.Cell
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Rendered
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Encoding

@[expose] public section

/-!
# The complete ordinary nonprincipal table in its two presentations

The threshold test is on the order of the simple image. A large
image uses its natural letters. Both presentations use the same
label action, ordered generators, representatives and packet fields.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.SingleExponential

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)
    {b : ℕ} (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (aux : Solver) (ha : Physical aux)
    (hd : Num Γ d) (hD : ∀ a, 5 ≤ d a)
    (hw : Num Γ (fun a => workScale (d a)))

include h hx ha hw

theorem ordinaryBranch (hb : Num Γ (fun a => Job.Seed.cap (d a) b))
    (test : Branch w b)
    (hc : Presented Γ u x w (fun a => (localService (w a) (aut a) (hs a) (ho a) aux).chart))
    (j k : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Solvable.reply (u a)
      ((localService (w a) (aut a) (hs a) (ho a) aux).ordinaryEntry (j a) (k a))) :=
  h.ordinaryCell (fun a => localService (w a) (aut a) (hs a) (ho a) aux) hc j k hj hk
    (h.singleExponentialCell hx aut hs ho aux hc ha hw hb test j k hj hk)

include hd hD

theorem ordinaryEntry (j k : ∀ a, (w a).Row)
    (hj : Num Γ (fun a => (j a).val)) (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Solvable.reply (u a)
      ((localService (w a) (aut a) (hs a) (ho a) aux).ordinaryEntry (j a) (k a))) := by
  let pred := fun a => (w a).order (Origin (w a)) ≤ Job.Seed.cap (d a) b
  have hb := singleExponentialCutoff b hd hD hw
  apply cases_word (P := pred) (h.order_test (fun a => Origin (w a)) h.factorGens hb)
  · let e := @Subtype.val α pred
    have t := h.reindex e
    have hc := t.regular (fun z => aut (e z)) (fun z => hs (e z)) (fun z => ho (e z))
      (hb.reindex e) (fun z => z.property)
    exact t.ordinaryBranch (hx.reindex e) (fun z => aut (e z)) (fun z => hs (e z))
      (fun z => ho (e z)) aux ha (hw.reindex e) (hb.reindex e)
      (.inl fun z => z.property) (by simp only [chart_eq]; exact hc)
      (fun z => j (e z)) (fun z => k (e z)) (hj.reindex e) (hk.reindex e)
  · let e := @Subtype.val α (fun a => ¬pred a)
    have t := h.reindex e
    have hc := t.natural (fun z => aut (e z)) (fun z => hs (e z)) (fun z => ho (e z))
      (hd.reindex e) (fun z => z.property)
    exact t.ordinaryBranch (hx.reindex e) (fun z => aut (e z)) (fun z => hs (e z))
      (fun z => ho (e z)) aux ha (hw.reindex e) (hb.reindex e)
      (.inr fun z => z.property) (by simp only [chart_eq]; exact hc)
      (fun z => j (e z)) (fun z => k (e z)) (hj.reindex e) (hk.reindex e)

theorem ordinaryRendered :
    Terminal.Rendered Γ u (fun a => (M a).gens)
      (fun a => (localService (w a) (aut a) (hs a) (ho a) aux).ordinaryTable) := by
  refine ⟨h.rows,h.outerGenerators,?_⟩
  intro β Δ e r he j k hj hk
  exact (h.pull e r he).ordinaryEntry (hx.pull e r he) (fun z => aut (e z))
    (fun z => hs (e z)) (fun z => ho (e z)) aux ha (hd.pull e r he) (fun z => hD (e z))
    (hw.pull e r he) j k hj hk

variable (hg : ∀ a, GammaHat (d a) (M a).G)

theorem ordinaryPacket :
    Word Γ (fun a => ((localService (w a) (aut a) (hs a) (ho a) aux).ordinaryTable.packet
      ((M a).available (hg a))).encode) :=
  ((h.ordinaryRendered hx aut hs ho aux ha hd hD hw).display h.degree h.perms).congr
    (fun a => congrArg Tables.Packet.encode (Terminal.display_eq (h.view a).some (hg a) _))

theorem ordinaryMeasure :
    Num Γ (fun a => (localService (w a) (aut a) (hs a) (ho a) aux).ordinaryTable.measure
      ((M a).available (hg a))) :=
  (Num.const Γ 16).add (h.ordinaryPacket hx aut hs ho aux ha hd hD hw hg).length

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
