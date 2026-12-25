module

public import Isomorphism.LogSquared.FrameRAM.LocalFlatProject

@[expose] public section

/-! # Testing invariance and computing the next diagonal action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}

namespace MotionRead
theorem initial (d : Read Γ a) : MotionRead Γ (a := a) (fun i => (a i).act) := by
  constructor
  intro β Δ e inc g hg x hx
  exact (d.pull inc).move (g := g) (x := x) hg hx

variable (d : Read Γ a) (m : MotionRead Γ ρ)
include d m

theorem stable (u : Known Γ U) : Num Γ (fun i => bit (StableSpace (ρ i) (U i))) := by
  let n := fun i => (a i).order
  let l := fun z : Σ i, Fin (n i) => (a z.1).degree
  let Δ := Γ.bindFin n
  have j : Inclusion Γ Δ Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have k : Inclusion Δ (Δ.bindFin l) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let g := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2
  let v := fun z : Σ i, Fin (l i) => (a z.1.1).vectors.rows.get z.2
  have hg := numbered (Γ := Γ) (fun i => (a i).labels)
  have hv := numbered (Γ := Δ) (fun z => (a z.1).vectors)
  have f := Loaded.extend j k
  have hy := m.move f (fun z => g z.1) (hg.liftFin l) v hv
  exact every (fun i => (a i).labels) d.order
    (fun i b => ∀ x ∈ U i, ρ i b x ∈ U i)
    (every (Γ := Δ) (fun z => (a z.1).vectors) (d.lift n).degree
      (fun (z : Σ i, Fin (n i)) (x : (a z.1).V) => x ∈ U z.1 → ρ z.1 (g z) x ∈ U z.1)
      (implies (u.mem f v hv) (u.mem f _ hy)))

theorem fresh (u : Known Γ U) (v : Known Γ D) :
    Num Γ (fun i => bit (Flag.Fresh (ρ i) (U i) (D i))) :=
  bit_and (m.stable d v) (bit_and (bit_not (v.zero d)) (v.disjoint d u))

theorem split (u : Known Γ U) (v : Known Γ D) (hc : ∀ i, IsCompl (U i) (D i))
    (h : ∀ i, StableSpace (ρ i) (U i)) :
    MotionRead Γ (a := a) (fun i => Flag.split (ρ i) (hc i) (h i)) := by
  constructor
  intro β Δ e inc g hg x hx
  have dy := d.pull inc
  have ux := (u.pull inc).project dy (v.pull inc) (fun i => hc (e i)) (x := x) hx
  have iy := m.move inc g hg _ ux
  have iz := m.move inc g hg x hx
  have vz := (v.pull inc).project dy (u.pull inc) (fun i => (hc (e i)).symm) iz
  exact dy.add iy vz

end MotionRead
end Local

end Node

end GI.LogSquared.FrameRAM
end
