module

public import Isomorphism.LogSquared.FrameRAM.OrderedEquation

@[expose] public section

/-! # Produce the two concrete lists and prove the full equation for every stabilizer element -/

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

structure Problem (Γ : Formula.Context α) {b : α → Sheet} (w : ∀ i, (b i).Hit)
    (x : ∀ i, (b i).Mark) (t : ∀ i, (b i).group) (s : ∀ i, List (b i).group) : Prop where
  generators : PermList Γ (fun i => (s i).map (b i).repr)
  exact : ∀ i, listGroup (s i) = locker (x i)
  operators : Word Γ (fun i => Elimination.rows (b i).cols.tests ((b i).terms (s i)))
  source : Word Γ (fun i => Elimination.rows (b i).subChart.tests
    ((b i).images (s i) (b i).origin))
  target : Word Γ (fun i => Elimination.rows (b i).subChart.tests
    ((b i).images (s i) ((w i).destination (t i))))

theorem Ordered.problem (h : Ordered Γ D w x t)
    (entry : Entry Γ (fun i => (b i).node) l)
    (points : PointsRead Γ (fun i => (b i).node) ys)
    (mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (meet : Intersections Γ (a := fun i => (b i).node) m) :
    Problem Γ w x t (fun i => (w i).lockList (D i) (x i) (ys i) (m i)) := by
  have r : Board Γ b l ys := ⟨h.toRead,entry,points,mask⟩
  let s := fun i => (w i).lockList (D i) (x i) (ys i) (m i)
  have hs := h.lock entry points mask meet
  have ha := r.terms s hs
  exact ⟨hs,fun i => (w i).lock_eq _ _ _ _ (entry.full i) (points.full i),ha,
    h.toRead.images s ha (fun i => (b i).origin) h.data.left,
    h.toRead.images s ha (fun i => (w i).destination (t i)) (h.destination entry points mask)⟩

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
