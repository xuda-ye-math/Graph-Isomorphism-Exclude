module

public import GIMachine.Quartic.Solvable.Evaluate.Orbit

@[expose] public section

/-!
# Schreier generators with auxiliary words

Each orbit representative is already present as a tagged row. Correct
each one-letter extension by the inverse of its chosen representative.
The final membership compression retains a sublist, so it needs no new
multiplication of tags.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).v.G}

namespace Tagged

variable (h : Tagged Γ M s) (o : Operations Γ M)
    (x : ∀ a, (M a).v.X) (hx : Num Γ (fun a => ((M a).v.e (x a)).val))

include h o hx

theorem representative (one : ∀ a, 1 ∈ s a)
    (g : ∀ a, (M a).v.G) (hg : Scan.Table Γ (fun a => (M a).v.act (g a))) :
    Scan.Table Γ (fun a => (M a).v.act (Sift.representative (M a).v.D.ρ (x a) (s a) (g a))) ∧
    Word Γ (fun a => (M a).tag (Sift.representative (M a).v.D.ρ (x a) (s a) (g a))) := by
  have hr := Probe.representative (fun a => (M a).v) s x g o.degree h.perms hx hg
  exact ⟨hr,h.select o _ hr (fun a => Sift.representative_mem _ _ (one a) _)⟩

theorem residual (one : ∀ a, 1 ∈ s a)
    (g : ∀ a, (M a).v.G) (hg : Scan.Table Γ (fun a => (M a).v.act (g a)))
    (ht : Word Γ (fun a => (M a).tag (g a))) :
    Word Γ (fun a => (M a).tag (Sift.residual (M a).v.D.ρ (x a) (s a) (g a))) := by
  have hr := (h.representative o x hx one g hg).2
  exact o.mul g _ ht (o.inv _ hr)

theorem corrections (one : ∀ a, 1 ∈ s a) (letters : Tagged Γ M t)
    (g : ∀ a, (M a).v.G) (hg : Scan.Table Γ (fun a => (M a).v.act (g a)))
    (ht : Word Γ (fun a => (M a).tag (g a))) :
    Word Γ (fun a => (M a).tags ((t a).map fun u =>
      Sift.residual (M a).v.D.ρ (x a) (s a) (g a * u))) := by
  let n := fun a => (t a).length
  let r := fun z : Σ a, Fin (n a) => (t z.1).get z.2
  have hp := Probe.product (fun z : Σ a, Fin (n a) => (M z.1).v) (fun z => g z.1) r
    (o.degree.liftFin n) (hg.liftFin n) (Probe.read _ _ o.degree letters.perms)
  have hw := (o.liftFin n).mul (fun z => g z.1) r (ht.liftFin n) letters.entries
  apply tags_map (M := M) t _ letters.count
  exact (h.liftFin n).residual (o.liftFin n) (fun z => x z.1) (hx.liftFin n)
    (fun z => one z.1) (fun z => g z.1 * r z) hp hw

theorem stabilization :
    Tagged Γ M (fun a => Sift.stabilizerList (M a).v.D.ρ (x a) (s a)) := by
  let v := fun a => (M a).v
  let r := fun a => Sift.orbitReps (v a).D.ρ (x a) (s a)
  let n := fun a => (r a).length
  have hr := h.orbit o x hx
  have ht := h.letters o
  have rows := (hr.liftFin n).corrections (o.liftFin n) (fun z => x z.1) (hx.liftFin n)
    (fun _ => Sift.orbitReps_one _ _ _) (ht.liftFin n) (fun z => (r z.1).get z.2)
    (Probe.read v r o.degree hr.perms) hr.entries
  exact ⟨Probe.stabilizer v s x o.degree h.perms hx, tags_join (M := M) r (fun a g =>
    (Sift.letters (s a)).map fun u => Sift.residual (v a).D.ρ (x a) (r a) (g*u)) hr.count rows⟩

theorem fix : Tagged Γ M (fun a => (M a).v.D.fix (x a) (s a)) :=
  (h.stabilization o x hx).subset o (Probe.fix _ s x o.degree h.perms hx)
    (fun a => (compressWith_sublist (M a).v.D.member _).subset)

end Tagged

end GI.RAM.Quartic.Evaluate
