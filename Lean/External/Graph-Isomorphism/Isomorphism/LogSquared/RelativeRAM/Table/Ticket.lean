module

public import Isomorphism.LogSquared.RelativeRAM.Table.Operand

@[expose] public section

/-! # Writing the compressed split ticket without enlarging the base -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead
variable (a b : ∀ i, (x i).Coset)

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase (hintList)
namespace Coordinates
variable (h : Coordinates Γ x)
include h

theorem unpacked (ha : Word Γ (fun i => (x i).coset (a i)))
    (hb : Word Γ (fun i => (x i).coset (b i))) :
    Word Γ (fun i => ((x i).raw (a i) (b i)).encode) := by
  let R := fun i => (x i).R
  exact GI.Quartic.TableRAM.encode (h.shape a b)
    (hintList R (fun i => (R i).gens) h.size h.gens)
    (hintList R (fun i => (x i).T.relations) h.size h.head.rels)
    (hintList R (fun i => (x i).T.lifts) h.size h.head.lifts)
    (PermList.empty (fun _ => 0)) (h.operand a b a ha) (h.operand a b b hb)

theorem write (ha : Word Γ (fun i => (x i).coset (a i)))
    (hb : Word Γ (fun i => (x i).coset (b i))) :
    Word Γ (fun i => ((x i).ticket (a i) (b i)).val.encode) :=
  packed_word (u := fun i => (x i).raw (a i) (b i)) (h.unpacked a b ha hb)

end Coordinates

end GI.LogSquared.Wide.Wire.RelativeRun
end
