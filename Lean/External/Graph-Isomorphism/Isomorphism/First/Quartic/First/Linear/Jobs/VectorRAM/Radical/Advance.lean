module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Tape

@[expose] public section

/-!
# One transition, with both tests derived from the current tape
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

open GI.RAM.First.Quartic.Inflation.Affine

namespace Input

variable {α β : Type} {Γ : Context α} {p : α → Problem} {z : ∀ i, (p i).Frame}

variable (h : Input Γ p) (k : Known Γ (p := p) z) (active : ∀ i, ¬(p i).closed (z i))

include h k

theorem closed : Num Γ (fun i => bit ((p i).closed (z i))) :=
  Nonprincipal.included (fun i => (p i).v) _ _ h.degree k.current k.base

include active

theorem seed :
    Scan.Table Γ (fun i => (p i).v.act ((p i).seed (z i) (active i)).val) :=
  Step.chosen (fun i => (p i).v) (fun i => (z i).base) (fun i => (z i).current)
    (fun i => lt_of_le_not_ge (z i).above (active i)) h.degree k.base k.current

theorem upper : Nonprincipal.Given Γ (fun i => (p i).v)
    (fun i => (p i).upper (z i) (active i)) :=
  Nonprincipal.grow (fun i => (p i).v) (fun i => (p i).s) (fun i => (p i).full)
    (fun i => (z i).base) (fun i => ((p i).seed (z i) (active i)).val)
    h.degree h.roots k.base (h.seed k active)

theorem soluble : Num Γ (fun i => bit ((p i).soluble (z i) (active i))) :=
  Step.solvable (fun i => (p i).v) (fun i => (p i).upper (z i) (active i))
    (fun i => (p i).π) h.degree (h.upper k active) h.kernel

theorem reset (hs : ∀ i, (p i).soluble (z i) (active i)) :
    Word Γ (fun i => (p i).tape ((p i).next (z i))) := by
  apply (Labels.writePair (h.upper k active) h.top).congr
  intro i
  rw [(p i).reset (z i) (active i) (hs i)]
  rfl

theorem restrict (hs : ∀ i, ¬(p i).soluble (z i) (active i)) :
    Word Γ (fun i => (p i).tape ((p i).next (z i))) := by
  let u := fun i => (p i).sectionOf (z i) (active i) (hs i)
  have hr : Orbit.Input Γ u :=
    ⟨h.degree,h.parameter,h.scale,h.large,h.roots,k.base,h.seed k active⟩
  have reduced := hr.run (fun i => (z i).current.gens) k.current
  apply (Labels.writePair k.base reduced).congr
  intro i
  have hp := (p i).restrict (z i) (active i) (hs i)
  rw [Problem.tape,hp.1,Problem.encode,Problem.encode,hp.2]
  rfl

theorem advance : Word Γ (fun i => (p i).tape ((p i).next (z i))) := by
  let P := fun i => (p i).soluble (z i) (active i)
  apply Image.cases_word (h.soluble k active)
  · let e := @Subtype.val α P
    exact (h.reindex e).reset (k.reindex e) (fun j => active (e j)) (fun j => j.property)
  let e := @Subtype.val α (fun i => ¬ P i)
  exact (h.reindex e).restrict (k.reindex e) (fun j => active (e j)) (fun j => j.property)

omit active in
theorem step : Word Γ (fun i => (p i).tape ((p i).next (z i))) := by
  let P := fun i => (p i).closed (z i)
  apply Image.cases_word (h.closed k)
  · let e := @Subtype.val α P
    apply (k.reindex e).write.congr
    intro j
    rw [(p (e j)).halt (z (e j)) j.property]
  let e := @Subtype.val α (fun i => ¬ P i)
  exact (h.reindex e).advance (k.reindex e) (fun j => j.property)

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
