module

public import Isomorphism.LogSquared.FrameRAM.SummandSimple

@[expose] public section

/-! # Run the normal-factor cursor inside the socle preimage -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
structure Plan where
  v : Atom.View
  I : Type
  T : I → Type
  [group : ∀ i, Group (T i)]
  [simple : ∀ i, IsSimpleGroup (T i)]
  [perfect : ∀ i, Group.IsPerfect (T i)]
  π : v.G →* ∀ i, T i
  onto : Function.Surjective π
  d : ℕ
  bounded : GammaHat d (∀ i, T i)
  s : List v.G
  full : listGroup s = ⊤
  t : List v.G
  ker : listGroup t = π.ker

attribute [instance] Plan.group Plan.simple Plan.perfect

namespace Plan
variable (p : Plan)

def job : Socle.Problem where
  v := p.v
  L := ∀ i, p.T i
  π := p.π
  onto := p.onto
  d := p.d
  bounded := p.bounded
  s := p.s
  full := p.full
  t := p.t
  ker := p.ker
  free := free p.T

abbrev stage (j : ℕ) := p.job.state j
abbrev current (j : ℕ) := listGroup (p.stage j).l
abbrev ended (j : ℕ) := (p.stage j).closed

theorem initial : p.current 0 = ⊤ := p.full

theorem stops : p.ended p.job.count := by
  apply (p.job.done _).resolve_right
  have := (p.stage p.job.count).pos
  change ¬ ((p.stage p.job.count).fuel + _ ≤ _)
  omega

theorem last {j : ℕ} (h : p.ended j) : p.current j ≤ p.π.ker :=
  (p.v.D.outside_none _ _ h).trans p.ker.le

def length := Nat.find (show ∃ j, p.ended j from ⟨_,p.stops⟩)
theorem final : p.ended p.length := Nat.find_spec _
theorem short : p.length ≤ p.job.count := Nat.find_min' _ p.stops
theorem active (k : Fin p.length) : ¬ p.ended k.val := Nat.find_min _ k.isLt

abbrev seed (k : Fin p.length) : p.v.G := (p.stage k.val).seed (p.active k)

theorem atom (k : Fin p.length) : GI.Service.SimpleAt (p.π (p.seed k)) :=
  ((p.stage k.val).atom (p.active k)).property

theorem detects (k : Fin p.length) : ∃ i, p.π (p.seed k) i ≠ 1 := by
  by_contra! he
  exact (p.atom k).1 (funext he)

def index (k : Fin p.length) := (p.detects k).choose
theorem live (k : Fin p.length) : p.π (p.seed k) (p.index k) ≠ 1 := (p.detects k).choose_spec
end Plan

end Summand

end Node

end GI.LogSquared.FrameRAM
end
