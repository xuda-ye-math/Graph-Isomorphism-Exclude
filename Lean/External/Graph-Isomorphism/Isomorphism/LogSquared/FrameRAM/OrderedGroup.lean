module

public import Isomorphism.LogSquared.FrameRAM.OrderedKernel

@[expose] public section

/-! # Read the local generators in the original action without a quotient membership oracle -/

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

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}

variable {ys : ∀ i, List (b i).node.Y} {m : ∀ i, (b i).node.Meets}

theorem Ordered.lock (h : Ordered Γ D w x t)
    (entry : Entry Γ (fun i => (b i).node) l)
    (points : PointsRead Γ (fun i => (b i).node) ys)
    (mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (meet : Intersections Γ (a := fun i => (b i).node) m) :
    PermList Γ (fun i => ((w i).lockList (D i) (x i) (ys i) (m i)).map (b i).repr) := by
  let L := fun i => (w i).stabilizers (D i) (x i)
  let s := fun i => (L i).map (b i).group.subtype
  let u := fun i => (b i).node.supportedList (l i) (ys i) (b i).B
  have hs : PermList Γ (fun i => (s i).map (b i).node.act) := by
    apply Word.congr (h.toDisplay.traverse w x h.mark).2
    intro i
    simp only [s,List.map_map]
    rfl
  have ht := entry.supported (fun i => (b i).B) points mask
  have hq := Overlap.read (a := fun i => (b i).node) (m := m) (s := s) (t := u) meet hs ht
  apply Word.congr hq
  intro i
  exact congrArg (Codec.permutation _).list.put
    ((congrArg (List.map ⇑(b i).node.act)
      (GI.Service.liftList_map (b i).group _ ((w i).sub (D i) (x i) (ys i) (m i))).symm).trans
        List.map_map)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
