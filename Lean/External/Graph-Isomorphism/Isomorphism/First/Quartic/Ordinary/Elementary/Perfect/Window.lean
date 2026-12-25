module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Lift
public import GIMachine.Quartic.Elimination.Fixed
public import GIMachine.Quartic.Affine.Seed.Displacement

@[expose] public section

/-!
# The quotient window and its target before projection

The window is the common fixed space of the product generators. Evaluate
the original leaf matrices on those generators and carry out the same
kernel computation used by the semantic coordinates. For the target,
subtract the offset of the transporter before applying its inverse.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic

namespace Source

variable (u : Source) (a b : u.Orbit)

abbrev fixed := u.w.orbitRows u.s.gamma a
abbrev window := (u.w.orbitSystem u.s.gamma).window a
abbrev coords := u.w.orbitCoords u.s.gamma a
abbrev send := u.w.orbitSend u.s.gamma a b
abbrev job := u.task.leaf.job

def ambientTarget := u.N.action.act (u.send a b)⁻¹ (u.job.target - u.job.f (u.send a b))

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include ha

theorem productActions : Elimination.Actions Γ (fun i => (u i).N.action)
    (fun i => (u i).N.coords) (fun i => (u i).product (a i)) := by
  let L := fun i => (u i).product (a i)
  let n := fun i => (L i).length
  have p := h.product a ha
  have hn := Atom.Probe.count (l := L) (f := fun i => Jobs.cover (u i).N) p
  have ht := Atom.Probe.entries (l := L) (f := fun i => Jobs.cover (u i).N) p h.seed.degree
  have d := h.basic.leaf
  exact ⟨d.prime,d.width,d.basis,hn,((d.liftFin n).evaluate (fun z => (u z.1).s.view.faithful)
    (fun z => (L z.1).get z.2) ht).1⟩

theorem fixed : Word Γ (fun i => Elimination.rows (u i).N.coords.tests ((u i).fixed (a i))) := by
  have hz : Word Γ (fun i => Elimination.rows (u i).N.coords.tests []) :=
    Word.const Γ (Codec.nat.list.list.put [])
  exact (h.productActions a ha).fixed (fun _ => []) hz

theorem ambientTarget (b : ∀ i, (u i).Orbit) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Elimination.row (u i).N.coords.tests ((u i).ambientTarget (a i) (b i))) := by
  let g := fun i => (u i).send (a i) (b i)
  let d := h.basic.leaf
  have ht := h.send a b ha hb
  obtain ⟨hm,hf⟩ := d.evaluate (fun i => (u i).s.view.faithful) g ht
  have hd : Word Γ (fun i => Elimination.row (u i).N.coords.tests ((u i).job.f (g i))) := hf
  have hv : Word Γ (fun i => Elimination.row (u i).N.coords.tests (u i).job.target) := d.target
  have hs := Elimination.sub_row d.prime hv hd
  exact Operators.inverse (fun i => (u i).N.coords) (fun i => (u i).N.coords)
    (fun i => (u i).N.action.equiv (g i)) (fun i => (u i).job.target - (u i).job.f (g i))
    d.prime d.width d.width d.basis hm hs

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
