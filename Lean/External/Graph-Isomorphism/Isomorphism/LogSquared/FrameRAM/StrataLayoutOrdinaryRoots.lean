module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryExtend
public import GIReduce.LogSquared.Positions.TreeDualImageField

@[expose] public section

/-! # A splitting witness needs no enumeration of the field -/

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

open Polynomial

theorem all_roots (E : Type) [Field E] [Fintype E] :
    Polynomial.Splits ((X : E[X])^(Fintype.card E - 1) - C 1) := by
  have hn : 1 < Fintype.card E := Fintype.one_lt_card
  have hs : Polynomial.Splits ((X : E[X])^(Fintype.card E) - X) := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X hn,Finset.card_val,Finset.card_univ]
  apply hs.of_dvd (X_pow_sub_X_ne_zero hn)
  exact ⟨X,by rw [sub_mul,map_one,one_mul,← pow_succ,Nat.sub_add_cancel hn.le]⟩

variable {s : Session} (t : Ordinary s)

variable (r : t.Live) (h : t.Central)
theorem power_one (k : s.G) (hk : k ∈ s.f.ker) [Fintype (t.extension r h).E] :
    (t.ρ.act k).toLinearMap^(Fintype.card (t.extension r h).E - 1) = 1 := by
  let B := t.extension r h
  let u : B.E := (⟨_,t.obtainable k hk⟩ : t.fieldOps)
  let _ : Nontrivial t.d.V := t.positive_space r
  have hu : u ≠ 0 := by
    intro he
    have z : t.matrixAt k = 0 := congrArg (fun a : t.fieldOps => a.val) he
    obtain ⟨x,hx⟩ := exists_ne (0 : t.d.V)
    apply hx
    apply (t.ρ.act k).injective
    exact (LinearMap.congr_fun z x).trans (map_zero _).symm
  have hpow : u^(Fintype.card B.E - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one u hu
  apply t.d.included
  change t.forget _ = t.forget _
  rw [map_pow,map_one]
  exact congrArg (fun x : t.fieldOps => x.val) hpow

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
