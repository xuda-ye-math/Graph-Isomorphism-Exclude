module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Frame
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# Lifting a local reply to an orbit cell

The input is an arbitrary encoded answer over the numbered image. The
usual affine pull clips its generator list, chooses paired preimages,
adjoins the kernel and compresses the result. The shift then maps the
result back to the full ambient group, with no assumption on the reply.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source) (a b : u.Orbit) (r : (u.frame a).Raw)

abbrev restore := u.w.orbitRestore u.s.gamma a u.task.leaf.simple u.hn b r
abbrev entry := u.w.orbitEntry u.s.gamma a u.task.leaf.simple u.hn b r

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include hw ha hb

variable (r : ∀ i, ((u i).frame (a i)).Raw)
    (hr : Word Γ (fun i => Solvable.reply ((u i).localAction (a i)) (r i)))

include hr

set_option maxHeartbeats 520000 in
theorem restore :
    Word Γ (fun i => Solvable.reply ((u i).embed (a i))
      ((u i).restore (a i) (b i) (r i))) := by
  have projected : PermList Γ (fun i => ((u i).cover (a i)).gens.map ((u i).perm (a i))) := by
    dsimp only [Source.cover,GI.Vector.Affine.Job.Seed.orbitCover]
    exact h.projected hw a ha
  exact Affine.TopOnly.pull (h.cover a b ha hb) (fun i => (u i).coverView (a i))
    (fun i => (u i).perm (a i)) (h.degree hw a ha) projected
    (fun i => (u i).through (a i) (b i)) (fun i => (u i).chosen (a i) (b i)) r hr

theorem entry :
    Word Γ (fun i => Solvable.reply (Jobs.cover (u i).N)
      ((u i).entry (a i) (b i) (r i))) :=
  Solvable.shift (G := fun i => (u i).N.G) (H := fun i => (u i).stab (a i))
    (fun i => Jobs.cover (u i).N) (fun i => ((u i).stab (a i)).subtype)
    (fun i => (u i).send (a i) (b i)) (fun i => (u i).restore (a i) (b i) (r i))
    h.seed.degree (h.send a b ha hb) (h.restore hw a b ha hb r hr)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
