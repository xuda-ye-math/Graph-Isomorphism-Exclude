module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Emitter

@[expose] public section

/-!
# The diagonal rows and all generator patches
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Source

open GI.FiniteAlgebra.Transport

variable (s : Source)

abbrev overKernel := (Jobs.cover s.N).comp s.kernel.subtype
abbrev members := asMembers s.kernel s.gamma rfl
abbrev patches := s.quotient.patchesOf s.N.action s.roster s.members
abbrev syncBasis := s.quotient.generators s.N.action s.roster s.N.gens s.members
abbrev basis := s.task.principalGenerators s.x.F s.q.inside s.active

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable {f : ∀ s : Source, s.Sync → Bits} (hf : Printable f)

include hf in
theorem diagonal :
    Word Γ (fun i => Batch.encode ((u i).N.gens.map (u i).together) (f (u i))) := by
  let k := fun i => (u i).N.gens.length
  have hg := Atom.Probe.entries (l := fun i => (u i).N.gens)
    (f := fun i => ⇑(Jobs.cover (u i).N)) h.leaf.perms h.leaf.degree
  have hs := (h.liftFin k).together (fun w => (u w.1).N.gens.get w.2) hg
  exact Batch.mapped (fun i => (u i).N.gens) (fun i => ⇑(u i).together)
    (fun i => f (u i)) h.leaf.count (hf hs)

include hf in
theorem patchesAt (a : ∀ i, (u i).Label) (ha : Num Γ (fun i => ((u i).number (a i)).val))
    (ys : ∀ i, List (u i).kernel)
    (hy : PermList Γ (fun i => (ys i).map (u i).overKernel)) :
    Word Γ (fun i => Batch.encode ((ys i).map ((u i).single (a i))) (f (u i))) := by
  let k := fun i => (ys i).length
  have hn := Atom.Probe.count (l := ys) (f := fun i => ⇑(u i).overKernel) hy
  have hg := Atom.Probe.entries (l := ys) (f := fun i => ⇑(u i).overKernel)
    hy h.leaf.degree
  have hs := (h.liftFin k).single (fun w => a w.1) (ha.liftFin k)
    (fun w => (ys w.1).get w.2) hg
  exact Batch.mapped ys (fun i => ⇑((u i).single (a i))) (fun i => f (u i)) hn (hf hs)

omit h in
theorem indexAt (_ : Fields Γ u) : Num (Γ.bindFin fun i => (u i).roster.length)
    (fun w => ((u w.1).number ((u w.1).roster.get w.2)).val) :=
  (Num.finIndex Γ (fun i => (u i).roster.length)).congr fun w =>
    congrArg Fin.val ((u w.1).number_get w.2).symm

include hf in
theorem patches : Word Γ (fun i => Batch.encode (u i).patches (f (u i))) := by
  let k := fun i => (u i).roster.length
  have hm : PermList Γ (fun i => (u i).members.map (u i).overKernel) :=
    h.restricted.perms
  exact Batch.collect (fun i => (u i).roster)
    (fun i a => (u i).members.map ((u i).single a)) (fun i => f (u i)) h.count
    ((h.liftFin k).patchesAt hf (fun w => (u w.1).roster.get w.2) h.indexAt
      (fun w => (u w.1).members) (hm.liftFin k))

theorem generatorRows (b : ∀ i, (u i).Probe) :
    Word Γ (fun i => (u i).rowCodec.list.put
      ((u i).basis.map ((u i).fullRow (b i)))) := by
  have he := Batch.append (h.diagonal printRecord) (h.patches printRecord)
  exact he.congr fun i => (u i).record_list (u i).syncBasis (b i)

theorem roots (b : ∀ i, (u i).Probe) :
    PermList Γ (fun i => ((u i).direct (b i)).roots.map ((u i).direct (b i)).view.ρ.toPerm) :=
  (h.patches printImage).congr fun i => (u i).image_list (u i).patches (b i)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
