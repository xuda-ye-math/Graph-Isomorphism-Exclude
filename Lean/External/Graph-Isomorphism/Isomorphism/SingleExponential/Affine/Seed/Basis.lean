module

public import Isomorphism.SingleExponential.Affine.Seed.Window
public import GIMachine.Quartic.Affine.Operators.Basis

@[expose] public section

/-!
# Homogeneous rows from the component echelon

Elimination produces a basis without listing the quotient. In the
augmented basis the first coordinate is the affine scalar. The tail
is read in the computed component basis.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open Module ActionProgram

section

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V) (v : V) (r : ZMod p)

theorem column_values :
    Elimination.values (Coordinates.fromBasis (augmented b)).tests (v,r) =
      r.val :: Elimination.values (Coordinates.fromBasis b).tests v := by
  simp only [Elimination.values,Coordinates.fromBasis,List.finRange_succ,List.map_cons,
    List.map_map,Function.comp_def,Basis.coord_apply,repr_augmented,column_zero,column_succ]

theorem column_row :
    Elimination.row (Coordinates.fromBasis (augmented b)).tests (v,r) =
      Codec.nat.put (n+1) ++ (Codec.nat.put r.val ++
        (Elimination.row (Coordinates.fromBasis b).tests v).drop (n+1)) := by
  have e : (Elimination.values (Coordinates.fromBasis b).tests v).length = n := by
    rw [Elimination.values,List.length_map,Coordinates.fromBasis,List.length_map,List.length_finRange]
  rw [Elimination.row,column_values,Elimination.row]
  simp only [Codec.list,List.length_cons,List.flatMap_cons,e]
  rw [← show (Codec.nat.put n).length = n+1 from Codec.nat_length n,
    List.drop_left,Codec.nat_length]

end

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (w : x.Seed)

abbrev rank := (w.columnRows (Origin w)).length
abbrev basis : Basis (Fin (rank w)) (ZMod p) (localSpace w) :=
  Basis.mk (w.columnRows_correct (Origin w)).2
    ((rowSpan_range _).symm.trans (w.columnRows_correct (Origin w)).1).ge

theorem basis_list :
    (List.finRange (rank w)).map (basis w) = w.columnRows (Origin w) := by
  simp only [basis,rank,Basis.coe_mk,List.map_get_finRange]

abbrev probes := (Coordinates.fromBasis (w.columnBasis (Origin w))).tests

end

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

include h hx

theorem pivots :
    Word Γ (fun a => Elimination.rows (localChart (w a)).tests
      ((w a).columnRows (Origin (w a)))) :=
  Elimination.echelon (fun a => (localChart (w a)).tests) (fun a => (localChart (w a)).gens)
    hx.prime (chartWidth hx w) (h.chartGens hx)

theorem dimension : Num Γ (fun a => rank (w a)) :=
  Elimination.count (h.pivots hx)

theorem column (v : ∀ a, localSpace (w a)) (r : ∀ a, ZMod (p a))
    (hv : Word Γ (fun a => Elimination.row (localChart (w a)).tests (v a)))
    (hr : Coeff Γ r) :
    Word Γ (fun a => Elimination.row (probes (w a)) (v a,r a)) := by
  have n := h.dimension hx
  have front := n.add (Num.const Γ 1)
  have hb := Operators.toBasis (fun a => localChart (w a)) (fun a => basis (w a))
    hx.prime (chartWidth hx w) n
    ((h.pivots hx).congr fun a => by rw [basis_list]) v hv
  apply (front.put.append (hr.put.append (hb.drop front))).congr
  intro a
  exact (column_row (basis (w a)) (v a) (r a)).symm

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
