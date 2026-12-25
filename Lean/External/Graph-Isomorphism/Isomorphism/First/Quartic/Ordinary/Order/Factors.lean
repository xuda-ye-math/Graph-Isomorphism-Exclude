module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import GIMachine.First.Atom.Strong.Domain
public import GIMachine.First.Atom.Strip.Sequence
public import GIMachine.First.Atom.Pointwise.Roster
public import GIMachine.First.Quartic.Projection.Inflation.Plan.Width

@[expose] public section

/-!
# Visible factors of a permutation group order

Rebuild a strong list, fix the points before the selected level and
count the resulting orbit. At most one small factor is read per point.
Neither a group enumeration nor a unary group order is used.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Order

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Sift

section Chain

variable (v : Atom.View) (xs : List v.X) (s : List v.G)

def sizeAt (i : Fin xs.length) :=
  (orbitReps v.D.ρ (xs.get i) (fixMany v.D.ρ (xs.take i.val) s)).length

theorem product :
    (∏ i, sizeAt v xs s i) = Sift.order (tentative v.D.ρ xs s) := by
  induction xs generalizing s with
  | nil => simp [tentative,Sift.order]
  | cons x xs ih =>
    change (∏ i : Fin (xs.length+1), sizeAt v (x::xs) s i) = _
    rw [Fin.prod_univ_succ,tentative,Sift.order,Nat.mul_comm]
    exact congrArg (· * (orbitReps v.D.ρ x s).length) (ih (fixing v.D.ρ x s))

def factor := sizeAt v v.D.points (strongList v.D.ρ v.D.points s)

theorem factor_le (i : Fin v.D.points.length) : factor v s i ≤ v.D.points.length := by
  apply (orbitReps_length _ _ _).trans
  exact v.D.length.ge

theorem factor_pos (i : Fin v.D.points.length) : 0 < factor v s i :=
  List.length_pos_of_mem (orbitReps_one _ _ _)

theorem factor_order : (∏ i, factor v s i) = v.D.order s :=
  product v v.D.points (strongList v.D.ρ v.D.points s)

end Chain

variable {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)

theorem factor_num (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act)) :
    Num (Γ.bindFin (fun a => (v a).D.points.length)) (fun z => factor (v z.1) (s z.1) z.2) := by
  let n := fun a => (v a).D.points.length
  let L := fun a => strongList (v a).D.ρ (v a).D.points (s a)
  have hall := Atom.Pointwise.all_points v hn
  have hl := Atom.Strong.strongList v s (fun a => (v a).D.points) hn hs hall
  have horb := Atom.Strip.orbitAt (fun z : Σ a, Fin (n a) => v z.1)
    (fun z => L z.1) (fun z => (v z.1).D.points) Sigma.snd
    (hn.liftFin n) (hl.liftFin n) (hall.liftFin n) (Num.finIndex Γ n)
  exact horb.count.congr (fun _ => List.length_map _)

end GI.Quartic.Large.Linear.Engine.Order
