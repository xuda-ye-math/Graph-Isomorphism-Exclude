module

public import Isomorphism.LogSquared.FrameRAM.AlignRead

@[expose] public section

/-! # Read the source group generators, tail and shifted endpoint -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical


namespace Sheet
variable {b : α → Sheet}

variable (w : ∀ i, (b i).Hit)

theorem Read.parts (h : Read Γ b) :
    PermList Γ (fun i => (w i).success.gens.map ((b i).node.act.comp (b i).group.subtype)) ∧
    Scan.Table Γ (fun i => (b i).node.act (w i).success.tail) := by
  have t : Word Γ (fun i => (b i).node.output (some (w i).coset)) :=
    h.reply.congr fun i => congrArg (b i).node.output (w i).eq
  obtain ⟨s,r⟩ := Solvable.parts (fun i => (b i).node.act)
    (fun i => some (w i).coset) h.data.degree t
  refine ⟨?_,r⟩
  apply Word.congr s
  intro i
  change _ = (Codec.permutation _).list.put
    ((asMembers (b i).group (w i).coset.generators (w i).generated).map
      ((b i).node.act.comp (b i).group.subtype))
  rw [asMembers,List.map_map]
  exact congrArg (Codec.permutation _).list.put
    (List.attach_map_val (l := (w i).coset.generators) (f := ⇑(b i).node.act)).symm

theorem Read.target (h : Read Γ b) :
    Word Γ (fun i => (b i).node.put (w i).success.target) := by
  have t := (h.parts w).2
  have u := h.unit _ h.data.right _ t _ (fun i => (w i).chosen)
  exact h.data.shiftTarget _ _ t u

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
