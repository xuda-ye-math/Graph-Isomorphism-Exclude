module

public import Isomorphism.LogSquared.ExplicitRAM.Ports
public import Isomorphism.LogSquared.CoreRAM.Expand

@[expose] public section

/-!
# The numbered table traversal at the request scale

The packet supplies generators in their original order. The relations
come from the saved prefix. The visible action is used only for the
correctness proof, never as an extra input to the traversal.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame


namespace Transcript

variable {α : Type} {Γ : Context α} {x : α → Transcript} (main : GI.CFSG)

open GI.RAM.First.Labels

def tail (y : Transcript) :=
  (Codec.permutation y.m).list.put (y.C.relations.map y.C.group.subtype) ++
    (y.t.packet y.R).encode

def script (y : Transcript) := ((y.play main).requests y.f).map y.exchange

def answer (y : Transcript) := output y.C ((y.play main).run y.f)

theorem execute
    (hw : Word Γ (fun i => CoreRAM.expanded (x i).d (x i).tail)) :
    Plays Γ (fun i => (x i).script main) (fun i => (x i).answer main) := by
  unfold CoreRAM.expanded CoreRAM.header tail at hw
  obtain ⟨scale,hw⟩ := readNat hw
  obtain ⟨degree,hw⟩ := readNat hw
  obtain ⟨rel,input⟩ := readList hw
  let y := fun i => (x i).channel main
  have base := (GI.Quartic.TableRAM.read (x := fun i => (y i).inner.session) input).1
  have data : Given Γ (fun i => (x i).C) := ⟨base.degree,base.gens,rel⟩
  exact (Lifted.runAtRequest (x := y) degree scale input
    (fun i => (x i).sound main) (ports (x := x) main data)).congr
      (fun i => (x i).calls main) (fun i => (x i).result main)

end Transcript
end GI.LogSquared.Explicit.Wire
end
