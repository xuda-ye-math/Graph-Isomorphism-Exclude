module

public import GIMachine.Quartic.Affine.Seed.Cell
public import GIMachine.Quartic.Affine.Seed.Grid
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Complete diagonal input for a displayed local chart

Build all local fibers, greedily select the matching, and emit the
independent coset. In parallel the two generator columns retain their
common source order for the subsequent pullback.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.Quartic
open GI.RAM.Quartic.Aligned.Common

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} {x : Job M}
    (w : x.Seed)

variable {b : ℕ} (L : Job.Seed.Service b w (Origin w))

theorem independent_eq : independent (Short.ambient L.chart.n) L.grid = L.allowed := by
  unfold independent Job.Seed.Service.allowed
  split
  next h =>
    split
    · rfl
    next τ ht => cases h.symm.trans ht
  next σ h =>
    split
    next ht => cases h.symm.trans ht
    next τ ht =>
      obtain rfl := Option.some.inj (h.symm.trans ht)
      rfl

def packet (u : M.G →* Perm m) :=
  Codec.nat.put m ++ (Codec.nat.put L.chart.width ++
    (Driver.frame ((Codec.permutation m).list.put (M.gens.map u)) ++
      (Driver.frame ((Codec.permutation L.chart.width).list.put (M.gens.map L.chart.action)) ++
        Meet.tag L.allowed)))

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}

def Presented (Γ : Context α) (u : ∀ a, (M a).G →* Perm (m a))
    (x : ∀ a, Job (M a)) (w : ∀ a, (x a).Seed)
    (C : ∀ a, (w a).Chart (Origin (w a))) : Prop :=
  Num Γ (fun a => (C a).n) ∧ Loops Γ u x w (fun a => (C a).map)

theorem Presented.pull {C : ∀ a, (w a).Chart (Origin (w a))}
    (h : Presented Γ u x w C) {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i t, Δ.val (r i) t = Γ.val i (e t)) :
    Presented Δ (M := fun t => M (e t)) (fun t => u (e t)) (fun t => x (e t))
      (fun t => w (e t)) (fun t => C (e t)) := by
  refine ⟨h.1.pull e r hr,?_⟩
  intro γ Ξ a s hs g hg
  exact h.2 Ξ (e ∘ a) (s ∘ r) (fun i t => (hs (r i) t).trans (hr i (a t))) g hg

namespace Input

private theorem allowed_of_cells {b : ℕ} (L : ∀ a, Job.Seed.Service b (w a) (Origin (w a)))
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
    (hw : Num Γ (fun a => workScale (d a)))
    (hc : Presented Γ u x w (fun a => (service (w a) (aut a) (hs a) (ho a)).chart))

include h hx hw hc

private theorem presentCell (i j : ∀ a, (w a).Row)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => Meet.tag ((service (w a) (aut a) (hs a) (ho a)).grid.cell (i a) (j a))) :=
  h.cell hx aut hs ho hw hc.1 hc.2 i j hi hj

theorem allowed :
    Word Γ (fun a => Meet.tag (service (w a) (aut a) (hs a) (ho a)).allowed) := by
  let L := fun a => service (w a) (aut a) (hs a) (ho a)
  refine allowed_of_cells (Γ := Γ) (p := p) (d := d) (P := P) (M := M) (x := x)
    (w := w) (b := b) L hc.1 h.rows ?_
  intro β Δ e r hr i j hi hj
  exact (h.pull e r hr).presentCell (hx.pull e r hr)
    (fun t => aut (e t)) (fun t => hs (e t)) (fun t => ho (e t))
    (hw.pull e r hr) (hc.pull e r hr) i j hi hj

theorem packetWord :
    Word Γ (fun a => packet (w a) (service (w a) (aut a) (hs a) (ho a)) (u a)) := by
  have hn := h.rows.add (h.rows.mul hc.1)
  have ht := h.action (fun a => (service (w a) (aut a) (hs a) (ho a)).chart) hc.1 hc.2
  exact h.degree.put.append (hn.put.append ((Fields.frame_word h.perms).append
    ((Fields.frame_word ht).append (h.allowed hx aut hs ho hw hc))))

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
