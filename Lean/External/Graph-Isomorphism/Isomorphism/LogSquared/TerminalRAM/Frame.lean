module

public import Isomorphism.LogSquared.TerminalRAM.Reps
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Evaluate
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Restrict

@[expose] public section

/-! # The restricted solvable transport frame -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire.Payload.Motion (Leaf)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Frame.Quartic

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {e : ℕ}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

variable {x : α → Scene e}

theorem Input.pull (h : Input Γ x) {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) : Input Δ (fun z => x (e z)) :=
  ⟨⟨fun z => h.core.five (e z),fun z => h.core.live (e z),h.core.degree.pull e r he,
    h.core.scale.pull e r he,Jobs.Transport.Data.of_word (h.core.data.word.pull e r he)⟩,
    Word.pull h.lifts e r he⟩

theorem Input.liftFin (h : Input Γ x) (k : α → ℕ) :
    Input (Γ.bindFin k) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

namespace Scene

variable (x : Scene e)

abbrev H := listGroup x.S.gens
abbrev lower := x.N.restrict x.S.gens
abbrev restricted := x.lower.asSolvable x.S.solvable_restriction

def subgroup (h : x.N.points.Nodup) : Solvable.Frame where
  p := x.parent.p
  P := x.parent.P
  N := x.restricted
  n := x.parent.n
  e := x.N.number
  order := (Regular.Layers.Affine.Build.view x.N h).points

theorem subgroup_act (h : x.N.points.Nodup) :
    (x.subgroup h).act = (cover x.N).comp x.H.subtype := rfl

theorem projected {Y : Type} (f : x.N.G → Y) :
    x.restricted.gens.map (fun g => f g.val) = x.S.gens.map f :=
  List.map_map.symm.trans (congrArg (List.map f)
    (Solvable.Additive.member_projection _ x.S.gens rfl))

abbrev imageRows (g : x.N.G) :=
  (x.N.coords.gens.map (x.N.action.act g)).map (Elimination.values x.N.coords.tests)

theorem matrices (h : x.N.points.Nodup) :
    (x.subgroup h).matrices = Codec.nat.list.list.list.put (x.S.gens.map x.imageRows) :=
  congrArg Codec.nat.list.list.list.put (x.projected x.imageRows)

end Scene

set_option maxHeartbeats 400000 in
theorem Input.subgroup (h : Input Γ x) (ordered : ∀ i, (x i).N.points.Nodup) :
    Solvable.Data Γ (fun i => (x i).subgroup (ordered i)) := by
  refine ⟨h.core.data.prime,h.core.data.degree,Split.Presentation.width h.core.data,?_,
    Split.Presentation.basis h.core.data,?_⟩
  · apply Word.congr h.lifts
    intro i
    exact congrArg (Codec.permutation _).list.put
      ((x i).projected (cover (x i).N)).symm
  · let l := fun i => (x i).S.gens
    let f := fun i g => cover (x i).N g
    let n := fun i => (l i).length
    have hn := Atom.Probe.count (l := l) (f := f) h.lifts
    have ht := Atom.Probe.entries (l := l) (f := f) h.lifts h.core.data.degree
    have hw := Split.Presentation.matrix (h.liftFin n).core.data (fun z => (l z.1).get z.2) ht
    apply (Affine.collect Codec.nat.list.list l (fun i => (x i).imageRows) hn hw).congr
    intro i
    exact ((x i).matrices (ordered i)).symm

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd
end
