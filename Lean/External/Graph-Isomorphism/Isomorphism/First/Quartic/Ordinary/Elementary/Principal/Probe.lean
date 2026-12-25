module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.ProbePacket
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Restricted

@[expose] public section

/-!
# The kernel query at a visible type

The probe and comparison act on exactly the same supported points.
For the probe, each kernel generator is first included into the
stabilizer. There is no second choice of a local point ordering.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First GI.RAM.First.Image GI.Vector.Affine.Frame.Types GI.Abelian.Types

namespace Source

variable (s : Source) (a : s.Label)

abbrev probeFrame := s.task.probeFrame s.x.F a
abbrev probeInput := s.task.kernelInput s.x.F s.q.inside s.active a
abbrev probeAction := (s.probeInput a).localPart

def probe := Jobs.vectorWord (s.probeFrame a) (s.probeInput a) s.a.j.measure
  (1 : (GI.Abelian.Types.component a).operators) (1 : (GI.Abelian.Types.component a).operators)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    (h : Fields Γ u) (a : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))

include h ha

theorem probeTables :
    PermList Γ (fun i => ((u i).probeFrame (a i)).gens.map ((u i).probeAction (a i))) := by
  let l := fun i => ((u i).probeFrame (a i)).gens
  let f := fun i => (Jobs.cover (u i).N).comp (listGroup (u i).gamma).subtype
  let k := fun i => (l i).length
  have hl := Affine.Data.probePerms (M := fun i => (u i).N)
    (fun i => (u i).gamma) a h.gamma
  have count := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) hl
  have entries := Atom.Probe.entries (l := l) (f := fun i => ⇑(f i)) hl h.leaf.degree
  exact Atom.Probe.mapTables (l := l) (fun i => ⇑((u i).probeAction (a i))) count
    ((h.liftFin k).localTable (fun z => a z.1) (ha.liftFin k)
      (fun z => includeKernel (a z.1) ((l z.1).get z.2)) entries)

set_option maxHeartbeats 420000 in
theorem probe : Word Γ (fun i => (u i).probe (a i)) :=
  Jobs.Transport.forProbe h.leaf (fun i => (u i).view) (fun i => (u i).gamma)
    (fun i => (u i).task.leaf.simple) (fun i => (u i).task.leaf.positive) h.count a ha
    (fun i => (u i).probeInput (a i)) (fun _ => rfl) (fun _ => rfl)
    h.measure (h.support a ha) h.degree (h.probeTables a ha) h.gamma

omit ha in
theorem anchorProbe : Word Γ (fun i => (u i).probe ((u i).task.principalAnchor (u i).x.F)) :=
  h.probe _ h.anchor

end Fields


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
