module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Assemble
public import Isomorphism.First.Caller.Align.Exact

@[expose] public section

/-!
# The fibre exposed by a successful alignment

The same ordered transport computes the existence flag, the
translator, and the action pairs on the source and target children.
Only an actual success is allowed to enter the local policy.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

open GI.Graph.FirstPlans.Frame.Layers (alignInput alignOutput packet header)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)

namespace Input

variable (z : Input) (a b : Fin z.p.m)

abbrev search := transporter z.p.base z.p.σ a b
abbrev align := bundle z.p.base z.p.P a b z.padded

theorem packet_eq : header z.p.base z.p.ρ ++ z.D.grid z.padded =
    (packet z.p.base z.p.ρ z.padded).encode := by
  simp only [Subsets.Place.grid,packet,Tables.Packet.encode,header,First.Request.header,
    List.append_assoc]
  rw [← List.append_assoc
    (Codec.nat.put (Graph.FirstPlans.Frame.Layers.columns z.p.base z.p.ρ).length)]
  rfl

theorem align_success (w : GeneratorCoset z.p.H) (h : z.search a b = some w) :
    (z.align a b).output = true :: (First.Blocks.raw z.p.base z.p.P a z.padded w.rep).encode := by
  change transporter z.p.base z.p.σ a b = some w at h
  rw [align,output_wire,alignOutput,h]
  rfl

theorem align_failure (h : z.search a b = none) : (z.align a b).output = [false] := by
  change transporter z.p.base z.p.σ a b = none at h
  rw [align,output_wire,alignOutput,h]

end Input

structure Fibre where
  z : Input
  a : Fin z.p.m
  u : z.p.H

namespace Fibre

variable (x : Fibre)

abbrev D := x.z.D
abbrev raw := First.Blocks.raw x.z.p.base x.z.p.P x.a x.z.padded x.u
abbrev task := x.z.point.localMatch x.z.p.S x.z.p.x.r x.z.p.x.t x.z.p.hd x.z.padded x.a x.u
abbrev q := x.z.count x.a

end Fibre

structure Enabled {α : Type} (Γ : Context α) (x : α → Fibre) : Prop
    extends Given Γ (fun i => (x i).z) where
  left : Num Γ (fun i => (x i).a.val)
  raw : Word Γ (fun i => (x i).raw.encode)

variable {α β : Type} {Γ : Context α} {z : α → Input} {x : α → Fibre}

theorem Enabled.weaken {Δ : Context β} {e : β → α} (k : Enabled Γ x) (inc : Inclusion Γ Δ e) :
    Enabled Δ (x ∘ e) :=
  ⟨k.toGiven.weaken inc,k.left.pull e inc.port inc.value,k.raw.pull e inc.port inc.value⟩

theorem Enabled.arity (k : Enabled Γ x) : Num Γ (fun i => (x i).q) :=
  (k.raw.field (Num.const _ 1)).congr (fun i => by
    rw [First.Blocks.Raw.encode,field_succ,field_zero])

theorem Given.align (k : Given Γ z) (a b : ∀ i, Fin (z i).p.m)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => ((z i).align (a i) (b i)).output) := by
  have child : Word Γ (fun i => header (z i).p.base (z i).p.ρ) :=
    k.size.put.append (k.n.put.append k.points)
  have parent : Word Γ (fun i => header (z i).p.base (z i).p.σ) :=
    k.size.put.append (k.m.put.append k.toKnown.parentColumns)
  have cells := (child.append k.board).congr (fun i => (z i).packet_eq)
  have w := ha.put.append (hb.put.append (parent.append ((k.m.put.append k.parent).append cells)))
  apply First.Align.Bundle.output_word (z := fun i => (z i).align (a i) (b i))
  exact w.congr (fun i =>
    (wire_eq (z i).p.base (z i).p.P (a i) (b i) (z i).padded).symm)

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

