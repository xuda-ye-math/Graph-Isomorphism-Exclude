module

public import Isomorphism.LogSquared.FrameRAM.ImageLift

@[expose] public section

/-! # Read lifts through the paired action with the same list order on both sides -/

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

open GI.RAM.ShortRead
variable {u : ∀ i, Numbering (x i)}

structure Projected (Γ : Formula.Context α) {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I}
    (D : ∀ i, (b i).node.Book (l i)) (w : ∀ i, (b i).Hit)
    (x : ∀ i, (b i).Mark) (t : ∀ i, (b i).group) (u : ∀ i, Numbering (x i)) : Prop
    extends Ordered Γ D w x t where
  width : Num Γ (fun i => (u i).degree)
  rows : PermList Γ (fun i => (stabilizerGens (D i) (w i) (x i)).map
    ((u i).act.comp (send (x i))))

theorem Projected.lift (h : Projected Γ D w x t u)
    (y : ∀ i, image (x i)) (hy : Scan.Table Γ (fun i => (u i).act (y i))) :
    Scan.Table Γ (fun i => atRow (x i) (((u i).lifts (D i) (w i)).pick (y i))) :=
  Pullback.preimage (fun i => atRow (x i)) (fun i => (u i).act)
    (fun i => atRow_inj (x i)) (fun i => (u i).faithful) (fun i => send (x i))
    (fun i => stabilizerGens (D i) (w i) (x i)) h.data.degree h.width
    h.stabilizer h.rows y hy

theorem topWord {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}
    (p : ∀ i, G i →* Perm (m i)) (s : ∀ i, List (G i))
    (hm : Num Γ m) (hs : PermList Γ (fun i => (s i).map (p i))) :
    Word Γ (fun i => Pullback.coset (p i) ⟨s i,1⟩) := by
  apply (Word.append hs (Scan.Table.identity hm)).congr
  intro i
  simp only [Pullback.coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,map_one]

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
