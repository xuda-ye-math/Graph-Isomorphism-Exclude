module

public import Isomorphism.SingleExponential.Affine.Seed.Cell

@[expose] public section

/-!
# The complete independent product in the local chart

Both branches provide the same liftable group and the same two
ordered lists. Filling the label table uses exactly the preceding
local decisions, including their chosen representatives.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.SingleExponential GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}

namespace Input

private theorem allowedByGrid {b : ℕ} (L : ∀ a, Job.Seed.Service b (w a) (Origin (w a)))
    (hn : Num Γ (fun a => (L a).chart.n)) (hq : Num Γ (fun a => (w a).points.length))
    (hc : ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ j t, Δ.val (r j) t = Γ.val j (e t)) → ∀ i j : ∀ t, (w (e t)).Row,
        Num Δ (fun t => (i t).val) → Num Δ (fun t => (j t).val) →
        Word Δ (fun t => Meet.tag ((L (e t)).grid.cell (i t) (j t)))) :
    Word Γ (fun a => Meet.tag (L a).allowed) := by
  let q := fun a => (w a).points.length
  let m := fun z : Σ a, Fin (q a) => q z.1
  have cells := hc ((Γ.bindFin q).bindFin m) (fun t => t.1.1) (fun i => some (some i))
    (fun _ _ => rfl) (fun t => t.1.2) Sigma.snd
    ((Num.finIndex Γ q).liftFin m) (Num.finIndex (Γ.bindFin q) m)
  apply (grid_word (n := fun a => (L a).chart.n) (fun a => (L a).grid) hn hq cells).congr
  intro a
  exact congrArg Meet.tag (independent_eq (w a) (L a))


variable (h : Input Γ u x w) (hx : Data Γ u x) {b : ℕ}
    (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (aux : Solver) (ha : Physical aux)
    (hw : Num Γ (fun a => workScale (d a))) (hb : Num Γ (fun a => Job.Seed.cap (d a) b))
    (test : Branch w b)
    (hc : Presented Γ u x w (fun a => (localService (w a) (aut a) (hs a) (ho a) aux).chart))

include h hx ha hw hb test hc

theorem singleExponentialAllowed :
    Word Γ (fun a => Meet.tag (localService (w a) (aut a) (hs a) (ho a) aux).allowed) := by
  let L := fun a => localService (w a) (aut a) (hs a) (ho a) aux
  refine allowedByGrid (Γ := Γ) (p := p) (d := d) (P := P) (M := M) (x := x)
    (w := w) (b := b) L hc.1 h.rows ?_
  intro β Δ e r hr i j hi hj
  exact (h.pull e r hr).singleExponentialCell (hx.pull e r hr)
    (fun t => aut (e t)) (fun t => hs (e t)) (fun t => ho (e t))
    aux (hc.pull e r hr) ha (hw.pull e r hr) (hb.pull e r hr)
    (test.imp (fun t i => t (e i)) (fun t i => t (e i))) i j hi hj

theorem singleExponentialPacketWord :
    Word Γ (fun a => packet (w a) (localService (w a) (aut a) (hs a) (ho a) aux) (u a)) := by
  have hn := h.rows.add (h.rows.mul hc.1)
  have ht := h.action (fun a => (localService (w a) (aut a) (hs a) (ho a) aux).chart) hc.1 hc.2
  exact h.degree.put.append (hn.put.append ((Fields.frame_word h.perms).append
    ((Fields.frame_word ht).append (h.singleExponentialAllowed hx aut hs ho aux ha hw hb test hc))))

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
