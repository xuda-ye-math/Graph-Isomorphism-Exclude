module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Cell
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Packet
public import GIMachine.Quartic.Affine.Induced.Numbered
public import GIReduce.Bound.Ordinary.Elementary.Available

@[expose] public section

/-!
# Encoding the table submitted by the local orbit solver

The seed formulas use a visible numbering. The semantic reduction
takes the numbering of the affine cover. The point-order invariant
identifies these numberings, so the result is the literal input to
the table reduction, including the order of paired generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.Quartic

open GI.Quartic
open GI.Vector.Homogeneous.Terminal.Nonprincipal

private theorem display_eq {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : Descent.View M u) (hg : GammaHat d M.G) (t : Tables.Input M.G) :
    TablePacket.display u M.gens t = t.packet (M.available hg) := by
  have he := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

variable (hs : ∀ a, (M a).action.Simple)
    (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (hw : Num Γ (fun a => workScale (d a)))

include h

theorem outerGenerators : PermList Γ (fun a => (M a).gens.map (w a).rowAction.toPerm) := by
  let s := fun a => (M a).gens
  let k := fun a => (s a).length
  have hl := Atom.Probe.count (l := s) (f := fun a => u a) h.perms
  have hg := Atom.Probe.entries (l := s) (f := fun a => u a) h.perms h.degree
  apply Atom.Probe.mapTables (l := s) (fun a => (w a).rowAction.toPerm) hl
  exact (h.liftFin k).outer (fun z => (s z.1).get z.2) hg

variable (hg : ∀ a, GammaHat (d a) (M a).G)

include hx hw

theorem directPacket :
    Word Γ (fun a =>
      ((Rows.build (w a) (hs a) (ho a)).table.packet ((M a).available (hg a))).encode) := by
  let t := fun a => (Rows.build (w a) (hs a) (ho a)).table
  have ht : Word Γ (fun a => (TablePacket.display (u a) (M a).gens (t a)).encode) := by
    refine TablePacket.assemble u (fun a => (M a).gens) t h.degree h.rows h.perms
      h.outerGenerators ?_
    intro β Δ e r he i j hi hj
    exact (h.pull e r he).directCell (hx.pull e r he) (fun z => hs (e z)) (fun z => ho (e z))
      (hw.pull e r he) i j hi hj
  exact ht.congr fun a => congrArg Tables.Packet.encode (display_eq (h.view a).some (hg a) (t a))

theorem directMeasure :
    Num Γ (fun a => (Rows.build (w a) (hs a) (ho a)).table.measure ((M a).available (hg a))) :=
  (Num.const Γ 16).add (h.directPacket hx hs ho hw hg).length

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
