module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSimple
public import GIReduce.LogSquared.Positions.TreeDualImageCommute

@[expose] public section

/-! # The surviving operator algebra has no singular nonzero element -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {s : Session} (d : Equation s) (j : ℕ) (c : GeneratorCoset s.G)

/-- The kernel acts through a division algebra commuting with all current
operators. This condition, unlike simplicity, persists on restriction. -/
abbrev scalars :=
  Algebra.adjoin (ZMod s.p) (Set.range fun k : s.f.ker => d.ρ.act k.val)

structure Central : Prop where
  commute : d.scalars ≤ d.ρ.intertwiners ⊤
  agreement : ∀ x y, s.δ x = s.δ y → d.ρ.act x = d.ρ.act y
  regular : ∀ T ∈ d.scalars, T ≠ 0 → Function.Injective T

attribute [local instance] finite

theorem central_restrict {G H B W : Type} {p : ℕ} [Fact p.Prime] [Group G] [Group H] [Group B] [Finite G]
    [AddCommGroup W] [Module (ZMod p) W] [Module.Finite (ZMod p) W]
    (f : G →* H) (δ : G →* B) {M : ℕ} (lay : ImageLayer f δ p M)
    (ρ : LinearRight (ZMod p) G W) (hs : ρ.Simple)
    (t : s.G →* G) (k : ∀ g ∈ s.f.ker, t g ∈ f.ker) :
    (Algebra.adjoin (ZMod p) (Set.range fun x : s.f.ker => ρ.act (t x.val)) ≤
      (ρ.comap t).intertwiners ⊤) ∧
    ∀ A ∈ Algebra.adjoin (ZMod p) (Set.range fun x : s.f.ker => ρ.act (t x.val)),
      A ≠ 0 → Function.Injective A := by
  let b := Module.finBasis (ZMod p) ρ.operators
  have sub : Algebra.adjoin (ZMod p) (Set.range fun x : s.f.ker => ρ.act (t x.val)) ≤
      ρ.commutant b := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    exact genuine_central f δ lay ρ hs b _ (k _ x.property)
  constructor
  · intro T ht
    rw [LinearRight.intertwines_iff]
    intro g _
    exact ρ.commutant_commutes b ⟨T,sub ht⟩ ⟨_,ρ.act_mem (t g)⟩
  intro T ht nt
  have u := ρ.kernel_stable b ⟨T,sub ht⟩
  exact LinearMap.ker_eq_bot.mp ((hs _ (fun g => (u g).le)).resolve_right
    (fun e => nt (LinearMap.ker_eq_top.mp e)))

theorem central_part (hc : answers (some c) = (d.chief (j+1)).up.fibre) :
    ((d.quotientPart j c).inside (d.quotient_contains j c hc)).Central := by
  have h := central_restrict (p := s.p) (W := d.component j) (s := s.tail c) s.f s.δ s.layer (d.rep j) (d.simple j)
    (Tail.group c).subtype (fun _ hk => hk)
  refine ⟨h.1,?_,h.2⟩
  intro x y he
  exact genuine_agree (V := d.component j) s.δ (d.rep j) (d.simple j) s.layer.primary
    (x := (x : Tail.group c).val) (y := (y : Tail.group c).val) he
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
