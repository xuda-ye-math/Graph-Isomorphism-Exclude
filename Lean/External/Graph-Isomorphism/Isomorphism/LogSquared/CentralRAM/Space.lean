module

public import Isomorphism.LogSquared.CentralRAM.Prepend
public import GIMachine.Quartic.Affine.Principal.Size

@[expose] public section

/-! # Uniform bounds for the two directions of centralizer descent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Position
variable (main : GI.CFSG) (r : ℕ) {u : Leaf j} (z : Position u)

def degreeCap (u : Leaf j) := u.M.dimension^2 * Central.band u.d u.M.dimension

def rowCap (m n : ℕ) := m + 1 + (n + 1 + n * ((m+1)*(m+1)))

def limit (u : Leaf j) :=
  rowCap (degreeCap u) u.M.gens.length + (Principal.space u.M u.m)^17 + 1

theorem packed_bound (B : Pack z.node Chief.tablePower r) :
    (packedRows u.M.gens B.val.map).length ≤ rowCap (degreeCap u) u.M.gens.length := by
  have slots : B.val.slots ≤ u.M.dimension^2 := by
    conv_rhs => rw [u.M.dimension_eq]
    exact (Nat.lt_two_pow_self (n := B.val.slots)).le.trans (B.val.charge.trans (u.M.action.slotDegree_le _))
  have width : B.val.size ≤ degreeCap u := B.property.trans (Nat.mul_le_mul_right _ slots)
  rw [packedRows,List.length_append,Codec.nat_length]
  refine Nat.add_le_add (Nat.succ_le_succ width) ?_
  have b := (Codec.permutation B.val.size).list_length_le
    (u.M.gens.map B.val.map) ((degreeCap u + 1)*(degreeCap u + 1)) (fun g _ => by
      rw [← pow_two]
      exact GI.Tables.Size.permutation (Nat.succ_le_succ width) g)
  rw [List.length_map] at b
  exact b

theorem fitsAnswer : (z.answer main r).length ≤ limit u := by
  rw [answer]
  cases z.result main r with
  | packed B =>
    exact Nat.succ_le_succ ((z.packed_bound r B).trans (Nat.le_add_right _ _))
  | restrict C =>
    exact Nat.succ_le_succ ((record_bound u.u u.view C.toRestriction).trans (Nat.le_add_left _ _))

variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} {q : ∀ i, Position (v i)} (h : ScanInput Γ v)

include h

theorem cap : Num Γ (fun i => degreeCap (v i)) :=
  (Cap.fixed_power h.data.dimension 2).mul ((Cap.fixed_power h.data.dimension 6).add
    (Cap.fixed_power h.degree ShortClass.degreePower))

theorem size : Num Γ (fun i => limit (v i)) := by
  have a := (cap h).add (Num.const Γ 1)
  have b := h.data.count
  exact ((a.add ((b.add (Num.const Γ 1)).add (b.mul (a.mul a)))).add
    (bound_num h.data)).add (Num.const Γ 1)

theorem capacity : Num Γ (fun i => Image.capacity (v i).m) := by
  have a := h.data.degree
  have b := a.add (Num.const Γ 1)
  have c := a.mul a
  exact (c.add (Num.const Γ 1)).add (c.mul (b.mul b))

end Position

end GI.LogSquared.CentralRAM
end
