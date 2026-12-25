module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryAbelian

@[expose] public section

/-! # Nonzero elements of the kernel algebra remain injective after restriction -/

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
namespace Ordinary

variable {s : Session} (t : Ordinary s)

abbrev scalars :=
  Algebra.adjoin t.d.F (Set.range fun x : s.f.ker => (t.ρ.act x.val).toLinearMap)

structure Central : Prop extends t.Commuting where
  regular : ∀ T ∈ t.scalars, T ≠ 0 → Function.Injective T

theorem commutes (h : t.Commuting) (T : End t.d.F t.d.V) (ht : T ∈ t.scalars) (g : s.G) :
    Commute (t.ρ.act g).toLinearMap T := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute ht
  rintro _ ⟨k,rfl⟩
  exact LinearMap.ext (h.exact_lifts g k.val k.property)

theorem central (h : t.Commuting) (u : t.Simple) : t.Central := by
  refine ⟨h,?_⟩
  intro T ht ne
  apply LinearMap.ker_eq_bot.mp
  refine (u T.ker ?_).resolve_right (fun e => ne (LinearMap.ker_eq_top.mp e))
  intro g x hx
  have a := LinearMap.congr_fun (t.commutes h T ht g).eq x
  exact a.symm.trans ((congrArg (t.ρ.act g) (LinearMap.mem_ker.mp hx)).trans (map_zero _))

theorem central_after (h : t.Central) (c : GeneratorCoset s.G) : (t.after c).Central := by
  refine ⟨t.commute_after h.toCommuting c,?_⟩
  have q : (t.after c).scalars ≤ t.scalars := by
    change Algebra.adjoin t.d.F (Set.range fun k : (s.tail c).f.ker =>
      (t.ρ.act k.val.val).toLinearMap) ≤ t.scalars
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self
      (f := fun k : s.f.ker => (t.ρ.act k.val).toLinearMap) ⟨x.val.val,x.property⟩)
  exact fun T ht => h.regular T (q ht)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
