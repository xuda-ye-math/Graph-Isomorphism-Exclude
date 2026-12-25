module

public import GIMachine.Quartic.Affine.Seed.Matrix
public import GIMachine.Enumeration.Affine.Seed.Cell
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Complete diagonal input for a displayed local chart
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.Enumeration
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}

namespace Input

private theorem allowed_of_cells_enumeration {b : ℕ} (L : ∀ a, Job.Seed.Service b (w a) (Origin (w a)))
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
    (main : GI.CFSG.Factors) (hw : Num Γ (fun a => workScale (d a)))
    (hc : Presented Γ u x w (fun a => (service (w a) (aut a) (hs a) (ho a)).chart))

include h hx main hw hc

private theorem enumerationPresentCell (i j : ∀ a, (w a).Row)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => Meet.tag ((service (w a) (aut a) (hs a) (ho a)).grid.cell (i a) (j a))) :=
  h.enumerationChartCell hx aut hs ho main hw hc.1 hc.2 i j hi hj

theorem enumerationAllowed :
    Word Γ (fun a => Meet.tag (service (w a) (aut a) (hs a) (ho a)).allowed) := by
  let L := fun a => service (w a) (aut a) (hs a) (ho a)
  refine allowed_of_cells_enumeration (Γ := Γ) (p := p) (d := d) (P := P) (M := M) (x := x)
    (w := w) (b := b) L hc.1 h.rows ?_
  intro β Δ e r hr i j hi hj
  exact (h.pull e r hr).enumerationPresentCell (hx.pull e r hr)
    (fun t => aut (e t)) (fun t => hs (e t)) (fun t => ho (e t))
    main (hw.pull e r hr) (hc.pull e r hr) i j hi hj

theorem enumerationPacketWord :
    Word Γ (fun a => packet (w a) (service (w a) (aut a) (hs a) (ho a)) (u a)) := by
  have hn := h.rows.add (h.rows.mul hc.1)
  have ht := h.action (fun a => (service (w a) (aut a) (hs a) (ho a)).chart) hc.1 hc.2
  exact h.degree.put.append (hn.put.append ((Fields.frame_word h.perms).append
    ((Fields.frame_word ht).append (h.enumerationAllowed hx aut hs ho main hw hc))))

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
