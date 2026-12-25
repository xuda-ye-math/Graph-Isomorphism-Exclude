module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Traverse

@[expose] public section

/-!
# Schreier corrections with actual matrix lifts

Each projected representative is lifted from the orbit traversal.
Multiply one extended lift by the inverse of its selected representative,
then compress the list by projected membership.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).E}

namespace Tagged

variable (h : Tagged Γ M s) (o : Operations Γ M) (x : ∀ a, (M a).v.X)
    (hx : Num Γ (fun a => ((M a).v.e (x a)).val))

include h o hx

theorem representative (one : ∀ a, 1 ∈ (M a).project (s a)) (g : ∀ a, (M a).v.G)
    (hg : Scan.Table Γ (fun a => (M a).v.act (g a))) :
    Scan.Table Γ (fun a => (M a).label ((M a).rep (s a) (x a) (g a))) ∧
    Word Γ (fun a => (M a).tag ((M a).rep (s a) (x a) (g a))) := by
  let l := fun a => (M a).project (s a)
  have hr := Probe.representative (fun a => (M a).v) l x g o.degree h.projected hx hg
  refine ⟨?_,h.pick o _ hr (fun a => Sift.representative_mem _ _ (one a) _)⟩
  apply Word.congr hr
  intro a
  simp only [Model.label,MonoidHom.comp_apply,(M a).rep_eq _ _ (one a),l]

theorem residual (one : ∀ a, 1 ∈ (M a).project (s a)) (g : ∀ a, (M a).E)
    (hg : Scan.Table Γ (fun a => (M a).label (g a)))
    (ht : Word Γ (fun a => (M a).tag (g a))) :
    Word Γ (fun a => (M a).tag ((M a).residual (s a) (x a) (g a))) := by
  have hr := (h.representative o x hx one (fun a => (M a).down (g a)) hg).2
  exact o.mul g _ ht (o.inv _ hr)

theorem corrections (one : ∀ a, 1 ∈ (M a).project (s a)) (letters : Tagged Γ M t)
    (g : ∀ a, (M a).E) (hg : Scan.Table Γ (fun a => (M a).label (g a)))
    (ht : Word Γ (fun a => (M a).tag (g a))) :
    Word Γ (fun a => (M a).tags ((t a).map fun u =>
      (M a).residual (s a) (x a) (g a * u))) := by
  let n := fun a => (t a).length
  let r := fun z : Σ a, Fin (n a) => (t z.1).get z.2
  have hp : Scan.Table (Γ.bindFin n) (fun z => (M z.1).label (g z.1 * r z)) := by
    apply Word.congr ((hg.liftFin n).mul (letters.tables o) (o.degree.liftFin n))
    intro z
    simp only [r,map_mul]
  have hw := (o.liftFin n).mul (fun z => g z.1) r (ht.liftFin n) letters.entries
  apply tags_map (M := M) t _ letters.count
  exact (h.liftFin n).residual (o.liftFin n) (fun z => x z.1) (hx.liftFin n)
    (fun z => one z.1) (fun z => g z.1 * r z) hp hw

theorem stabilization :
    Tagged Γ M (fun a => (M a).stabilizer (s a) (x a)) := by
  let r := fun a => (M a).orbit (s a) (x a)
  let n := fun a => (r a).length
  have hr := h.orbit o x hx
  constructor
  · apply Word.congr (Probe.stabilizer (fun a => (M a).v)
      (fun a => (M a).project (s a)) x o.degree h.projected hx)
    intro a
    dsimp only
    rw [← (M a).stabilizer_eq,Model.project,List.map_map]
    rfl
  · have rows := (hr.liftFin n).corrections (o.liftFin n) (fun z => x z.1) (hx.liftFin n)
      (fun z => (M z.1).one _ _) ((h.letters o).liftFin n) (fun z => (r z.1).get z.2)
      (hr.tables o) hr.entries
    exact tags_join (M := M) r (fun a g => (Sift.letters (s a)).map fun u =>
      (M a).residual (r a) (x a) (g*u)) hr.count rows

theorem fix : Tagged Γ M (fun a => (M a).fix (s a) (x a)) := by
  apply (h.stabilization o x hx).select o _
    (Probe.fix (fun a => (M a).v) _ x o.degree h.projected hx)
  intro a
  rw [Model.stabilizer_eq]
  exact (compressWith_sublist (M a).v.D.member _).subset

end Tagged
end GI.RAM.Auxiliary.SingleExponential.Components.Lift
