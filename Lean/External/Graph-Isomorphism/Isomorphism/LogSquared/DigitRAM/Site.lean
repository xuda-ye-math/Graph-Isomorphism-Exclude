module

public import Isomorphism.LogSquared.DigitRAM.Relations
public import Isomorphism.LogSquared.DigitRAM.Complete

@[expose] public section

/-! # A readable compact action with its original permutation numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

structure Site (j r : ℕ) where
  u : Leaf j
  A : Central.Pack u.M.initial Chief.tablePower r
  x : u.M.VectorPair
  k : ℕ
  hd : u.d ≤ k
  ha : A.val.size ≤ k

namespace Site
variable (s : Site j r)

def R : Numbered s.u.m s.u.m s.u.M.G where
  action := s.u.u
  injective := s.u.view.faithful
  gens := s.u.M.gens
  generated := s.u.M.generated
  classBound := GammaHat.of_injective _ s.u.view.faithful (GammaHat.perm (by simp))

abbrev H := hint s.A s.u.hs s.x s.R s.hd s.ha
abbrev f := ScalarTable.forget s.A
theorem hf : listGroup (s.H.lifts.map (ScalarTable.joint s.A)) = s.f.ker := lift_eq s.A

structure Shown (Γ : Formula.Context α) (s : α → Site j r) : Prop where
  data : reading Γ (fun i => (s i).u)
  size : Num Γ (fun i => (s i).A.val.size)
  map : PermList Γ (fun i => (s i).u.M.gens.map (s i).A.val.map)
  row : Word Γ (fun i => vector (s i).u (s i).x.source)

variable {s : α → Site j r} (h : Shown Γ s)
include h

theorem Shown.pull {β : Type} {Δ : Formula.Context β} (e : β → α)
    (h' : Inclusion Γ Δ e) : Shown Δ (fun i => s (e i)) :=
  ⟨h.data.change e h'.port h'.value,h.size.weaken h',h.map.weaken h',h.row.weaken h'⟩

end Site

end GI.LogSquared.DigitRAM.Fiber
end
