module

public import GIMachine.First.Affine.Chart.Letters.Cycles
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-!
# Computing one lift of each three-cycle

The conjugating permutations are evaluated in the original group.
Two conjugates represent the same quotient element precisely when
their quotient belongs to the given kernel. This realizes the capped
conjugacy orbit without enumerating the whole alternating group.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters.Ready

open Formula Image Atom

variable {α : Type} {Γ : Context α} {F : α → Frame}

theorem turn (h : Ready Γ F) {g : ∀ i, (F i).A} (hg : Visible Γ F g) :
    Visible Γ F (fun i => (F i).turn (g i)) :=
  h.mul (h.mul (h.inv hg) (t := fun i => (F i).hit.g) h.hit) hg

theorem conjugators (h : Ready Γ F) :
    PermList Γ (fun i => (F i).reps.map (F i).act) := by
  have hc : Num Γ (fun i => (F i).d ^ 3) := by
    apply ((h.degree.mul h.degree).mul h.degree).congr
    intro i
    rw [pow_succ, pow_two]
  refine Seed.stages (fun i => (F i).orbit) (fun i => (F i).z.marker)
    (fun i => (F i).act) (fun i => (F i).p.gens) h.size hc h.gens
    (fun i => (F i).reps_bound) ?_
  intro β Δ e r hr g t hg ht
  have m := h.pull (Δ := Δ) e r hr
  apply (m.same (m.turn (g := g) hg) (m.turn (g := t) ht)).congr
  intro b
  simp only [Frame.turn_project]

theorem triples (h : Ready Γ F) :
    PermList Γ (fun i => (F i).cycles.map (F i).act) := by
  let l := fun i => (F i).reps
  let f := fun i => ⇑(F i).act
  have hn := Probe.count (l := l) (f := f) h.conjugators
  have hr := Probe.entries (l := l) (f := f) h.conjugators h.size
  have ht := (h.liftFin (fun i => (l i).length)).turn (g := fun j => (l j.1).get j.2) hr
  apply Word.congr (Probe.mapTables (l := l) (fun i g => (F i).act ((F i).turn g)) hn ht)
  intro i
  simp only [Frame.cycles, List.map_map, Function.comp_def, l]

end GI.RAM.First.Affine.Chart.Letters.Ready
