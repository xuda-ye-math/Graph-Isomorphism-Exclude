module

public import GITheory.LogSquared.Models.Selected
public import GIReduce.LogSquared.Coordinates.LightPath
public import GIReduce.LogSquared.Coordinates.WholeIndex
public import GIReduce.LogSquared.Coordinates.NativeKernel
public import Integration.LogSquared.Covers
public import CFSG.LieType.Steinberg.CentralExt.SLMilnor

@[expose] public section

/-!
# A single model search using the pinned central-extension theorems
-/

set_option autoImplicit false

namespace GI.LogSquared.Models
open GI.LogSquared.Classical.Twist.Data

theorem native_covers : CoverFacts := by
  constructor
  · intro F _ _ n hn D _ f hf hk
    exact _root_.CFSG.LieType.Steinberg.CentralExt.SLClosed.sl_exists_section_of_four_le
      (m := n+1) (by omega) hf hk
  · intro F _ _ p r n _ _ hF hr hn
    exact sp_cover hF hr (by omega)
  · intro F _ _ p r n _ _ hF hr hn
    exact su_cover hF hr (by omega)

theorem selected_model {T : Type} [Group T] [DecidableEq T]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {u : List T}
    (main : GI.CFSG) (ha : ¬ GI.Simple.NaturalAlternating T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T) :
    match scan u with
    | none => Cheap T
    | some a => Ready hu a :=
  scan_ready native_covers main ha hu hun

end GI.LogSquared.Models

namespace GI.LogSquared.Coordinates
open Module
noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (main : GI.CFSG)

theorem family_bounds :
    let A := joined C native_covers main
    Fintype.card A.I ≤ N.action.weight ^ (132+widthPower) ∧
    (∑ i, finrank N.powerBase.K (A.W i)) ≤ N.action.weight ^ (132+widthPower+4) ∧
    Fintype.card (A.I × A.I) ≤ N.action.weight ^ ((132+widthPower)*2) :=
  bounds C native_covers main

theorem whole_slot (x : C.activeSlots) (hx : ¬ compress C x)
    (hr : (refined C native_covers main).rows x = none) :
    Residual C ((orbits C).embed ((orbits C).kind x)) :=
  retained C (orbits C) native_covers main x hx hr

theorem kernel_bound :
    N.action.left.ker ≤ (joined C native_covers main).labels.toPerm.ker :=
  relative C native_covers main

abbrev kept := Whole C native_covers main (orbits C)

theorem retained_bound {H X : Type} [Group H] [Finite X]
    (S : GI.Vector.Source.Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π) [Fintype (kept C main)] :
    (∏ x : kept C main, (restriction C x.val (orbits C)).index) *
      2^(∑ x : kept C main, weightAt C x.val (orbits C)) ≤ Nat.card X ^ sourcePower :=
  whole_cost C native_covers main (orbits C) S π hπ

theorem correlated_bound {B H X : Type} [Group B] [Group H] [Finite X]
    (f : B →* N.G) (S : GI.Vector.Source.Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π) [Fintype (kept C main)] :
    let L := allowed C native_covers main (orbits C) f
    (N.action.left.comp f).ker ≤ L ∧
    L.index * 2^(∑ x : kept C main, localWeight C (orbits C)
      (localKind C native_covers main (orbits C) x)) ≤ Nat.card X ^ sourcePower :=
  ⟨preserves_kernel C native_covers main (orbits C) f,
    allowed_cost C native_covers main (orbits C) f S π hπ⟩

variable {H X : Type} [Group H] [Finite X]
    (S : GI.Vector.Source.Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)

set_option maxHeartbeats 800000 in
include S hπ in
theorem positions_checked (a : (joined C native_covers main).I) :
    let _ := Fintype.ofFinite (kept C main)
    let R := original C native_covers main a
    let O := orbits C
    Fintype.card (R.Positions native_covers main O) ≤ Cutoff.slots N.action.weight ∧
    (∀ x, R.weight native_covers main O x ≤ Cutoff.width d N.action.weight) ∧
    (∀ x, Cutoff.threshold N.action.weight ≤ R.weight native_covers main O x →
      R.HeavyCover native_covers main O x) ∧
    (N.action.left.comp R.group.subtype).ker ≤ R.limit native_covers main O ∧
    (R.limit native_covers main O).index * 2^(R.scalarCharge native_covers main O) ≤
      GI.LogSquaredBudget 1024 Row.polynomialPower (N.action.weight + Nat.card X) d := by
  let _ := Fintype.ofFinite (kept C main)
  let R := original C native_covers main a
  let O := orbits C
  exact ⟨R.capacity native_covers main O, R.individual native_covers main O,
    fun _ h => R.heavy_cover native_covers main O h,
    R.limit_kernel native_covers main O, R.expense native_covers main O S π hπ⟩

set_option maxHeartbeats 750000 in
include S hπ in
theorem mixed_table {n t : ℕ} (hn : Nat.card X ≤ n) (hd : N.dimension ≤ n)
    (ht : 0 < t) (q : ℕ) (x : N.VectorPair) :
    let _ := Fintype.ofFinite (kept C main)
    let A := joined C native_covers main
    let T := supplied C native_covers main S π hπ hn
    ∀ B : Requests C native_covers main S π hπ hn t q,
    let L := entries C native_covers main S π hπ hn hd t q ht T B
    MatchTable.entryWork A x L ≤ correctedBudget d N.action.weight n t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) := by
  let _ := Fintype.ofFinite (kept C main)
  exact fun B => realized_leaf C native_covers main S π hπ hn hd t q ht B x

/-- The nonmodular caller supplies a dimension estimate on each original
active slot. The actual linear image has order prime to p. The faithful
permutation presentation in N need not be a source of the module. -/
theorem nonmodular_table {δ k t : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k)
    (ht : 0 < t) (q : ℕ) (hp : ¬ p ∣ Nat.card N.action.left.range) (x : N.VectorPair) :
    let _ := Fintype.ofFinite (kept C main)
    let A := joined C native_covers main
    ∀ B : Nonmodular.Tests C native_covers main e hd hi t q,
    let L := Nonmodular.entries C native_covers main e hd hi t q ht hp
      (Nonmodular.reuse C native_covers main e hd hi t q B)
    MatchTable.entryWork A x L ≤
        (N.action.weight + N.dimension + δ + 3)^Nonmodular.power k t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) := by
  let _ := Fintype.ofFinite (kept C main)
  exact fun B => Nonmodular.table C native_covers main e hd hi t q ht hp
    (Nonmodular.reuse C native_covers main e hd hi t q B) x

omit [Nontrivial N.V] in
set_option maxHeartbeats 900000 in
theorem nonmodular_path (R : N.Restriction) (D : R.child.Chief) {δ k t : ℕ} (e : D.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (D.movingType i) ≤ (e i ^ 2)^k)
    (ht : 0 < t) (q : ℕ) (hp : ¬ p ∣ Nat.card N.action.left.range) (x : R.child.VectorPair) :
    let _ := R.child.dimension_pos_iff.mp R.positive
    let _ := Fintype.ofFinite (Whole D native_covers main (orbits D))
    let A := joined D native_covers main
    ∀ B : Nonmodular.Tests D native_covers main e hd hi t q,
    let L := Nonmodular.entries D native_covers main e hd hi t q ht (R.coprime_image hp) (Nonmodular.reuse D native_covers main e hd hi t q B)
    MatchTable.entryWork A x L ≤ (2*N.dimension + δ + 3)^Nonmodular.power k t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish D.simple x z) :=
  Nonmodular.along_path R D native_covers main e hd hi ht q hp x

end Native
end

end GI.LogSquared.Coordinates
