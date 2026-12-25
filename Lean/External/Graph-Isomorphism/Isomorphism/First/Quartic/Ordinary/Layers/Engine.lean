module

public import Isomorphism.First.Quartic.Ordinary.Layers.Data
public import Isomorphism.First.Quartic.Ordinary.Ports.Read

@[expose] public section

/-!
# Passing the measured frame to the ordinary traversal formulas

Strip the two framed records from the packet and recover the
one-coordinate packet measure. The allowance is computed from the
degree scale that is already available on this path.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.Quartic.Aligned.Common GI.Quartic.Large.Linear

def Input.sample (x : Input) : Engine.Sample := ⟨x.d,x.hd,x.j⟩

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

theorem Given.engine (h : Given Γ x) (scale : Num Γ (fun i => (Scales.mk (x i).d).W)) :
    Engine.Given Γ (fun i => (x i).sample) .frame := by
  have hw := h.frame
  unfold packet FrameTable.Promotion.wrap at hw
  have hp : Word Γ (fun i => (x i).sample.j.payload.encode) :=
    (Fields.split (Fields.split hw).2).2
  exact Engine.Given.ofWork h.degree hp scale

theorem Input.single_answer (x : Input) (z : PairedAnswer x.j) :
    x.answer z = x.sample.pairs (singlePairs x.j x.hd z) := by
  cases z with
  | none => rfl
  | some a =>
    let e := Tables.Pair.embed x.j.cover.group
    let r := e.prodMap e
    change _ = (Rows.code x.j.degree).option.put
      (some ((a.generators.map r).map x.sample.twin,x.sample.twin (r a.rep)))
    erw [List.map_map]
    rfl

theorem single {z : ∀ i, PairedAnswer (x i).j}
    (hz : Word Γ (fun i => (x i).answer (z i))) :
    Engine.AtPairs Γ (fun i => (x i).sample)
      (fun i => singlePairs (x i).j (x i).hd (z i)) :=
  hz.congr fun i => (x i).single_answer (z i)

end GI.Quartic.OrdinaryRAM.Regular.Layers
