module

public import Isomorphism.LogSquared.QuotientRAM.Movement

@[expose] public section

/-! # The permutation of the factors induced by a given element -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Affine.Chart GI.RAM.First.Direct.Coordinate

namespace Piece

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i)) (h : Given p Γ)

include h

theorem bound : Num Γ (fun i => (p i).representatives.length) :=
  (seed_and_orbit p h).2.2.count.congr fun _ => List.length_map _

theorem liftFin (k : α → ℕ) :
    Given (fun w : Σ i, Fin (k i) => p w.1) (Γ.bindFin k) :=
  ⟨⟨h.cover.degree.liftFin k,Word.liftFin h.cover.gens k,Word.liftFin h.cover.relations k⟩,
    Word.liftFin h.upper k⟩

theorem position (j : ∀ i, (p i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (z i).group.subtype ((p i).pos (j i))) :=
  Atom.Probe.get (l := fun i => (p i).representatives) (f := fun i => (z i).group.subtype)
    (seed_and_orbit p h).2.2 h.cover.degree (i := j) hj

theorem destination (j : ∀ i, (p i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (z i).group) (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i))) :
    Num Γ (fun i => ((p i).movement.act (j i) (g i)).val) := by
  obtain ⟨mark,s,r⟩ := seed_and_orbit p h
  have step : Scan.Table Γ (fun i => (z i).group.subtype ((p i).pos (j i) * g i)) :=
    Word.congr ((position p h j hj).mul hg h.cover.degree) (fun _ => rfl)
  exact Orbit.sectionIndex (fun i => (p i).job) (fun i => (p i).job.seed)
    h.cover.degree mark s r (fun i => (p i).pos (j i) * g i) step
    (fun i => index (p i).job.seed (j i) (g i)) (fun _ => located _ _ _)

theorem permutation (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i))) :
    Scan.Table Γ (fun i => (p i).movement.actEquiv (g i)) := by
  let k := fun i => (p i).representatives.length
  have he := destination (fun w : Σ i, Fin (k i) => p w.1) (liftFin p h k)
    (fun w => w.2) (Num.finIndex Γ k) (fun w => g w.1) (hg.liftFin k)
  exact Scan.table (k := k) (p := fun i => (p i).movement.actEquiv (g i)) (bound p h) he

end Piece

end GI.LogSquared.QuotientChief
end
