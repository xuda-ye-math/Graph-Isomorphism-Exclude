module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Origin
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Pair
public import GIReduce.Abelian.Types.Ordinary.Quartic.Profile

@[expose] public section

/-!
# One physical comparison word from a live origin

The local point action is isolated from the group calculation. Given that
column and its degree, the remaining fields are obtained from the packet
and the two ordered primitive projectors.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image GI.Vector.Affine.Frame.Types GI.Abelian.Types

namespace Source

variable (s : Source) (a b : s.Label)

abbrev scan := s.task.typeScan s.x.F s.q.inside s.active
abbrev support := (s.scan.site a).length
abbrev component := s.task.comparisonFrame s.x.F a
abbrev relative := s.task.comparisonInput s.x.F s.q.inside s.active s.x.exact a
abbrev localAction := (s.relative a).localPart
abbrev align := GI.Vector.Affine.Frame.Types.align s.N s.gamma s.task.leaf.simple
  s.task.leaf.positive a b

end Source

def Origin.comparison (z : Origin) (a b : z.Label) :=
  Jobs.vectorWord (z.component a) (z.relative a) z.a.j.measure
    (GI.Abelian.Types.column a z.v) (wanted a (z.align a b) z.target)

variable {α : Type} {Γ : Formula.Context α} {u : α → Origin}

theorem Seen.comparison (h : Seen Γ u)
    (a b : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (hb : Word Γ (fun i => (u i).projection (b i)))
    (hw : Num Γ (fun i => (u i).support (a i)))
    (hl : PermList Γ (fun i => ((u i).component (a i)).gens.map ((u i).localAction (a i)))) :
    Word Γ (fun i => (u i).comparison (a i) (b i)) := by
  exact Jobs.Transport.forPair h.data.leaf (fun i => (u i).view)
    (fun i => (u i).gamma) (fun i => (u i).task.leaf.simple)
    (fun i => (u i).task.leaf.positive) h.data.count a ha b hb
    (fun i => (u i).task.top (u i).x.F) (fun i => (u i).relative (a i))
    (fun _ => rfl) (fun _ => rfl)
    (fun i => (u i).v) (fun i => (u i).target) h.data.measure hw h.data.degree
    h.data.top hl h.data.gamma h.origin h.target

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
