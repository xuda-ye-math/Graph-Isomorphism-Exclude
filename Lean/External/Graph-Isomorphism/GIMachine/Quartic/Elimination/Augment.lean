module

public import GIMachine.Quartic.Elimination.Data

@[expose] public section

/-!
# Homogeneous equations and the output coordinates

The equations test T x − c b on the augmented row (c,x). A separate
table records c and the requested coordinates of x. The test family
on the target and the output family on the source can have different
lengths, including zero.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (cs ds : List (V →ₗ[ZMod p] ZMod p)) (xs : List V)

variable {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (ts : List (W →ₗ[ZMod p] ZMod p)) (T : V →ₗ[ZMod p] W) (b : W)

def lifted := LinearMap.fst (ZMod p) (ZMod p) V ::
  cs.map fun c => c.comp (LinearMap.snd (ZMod p) (ZMod p) V)

def equations := ts.map fun c => c.comp (Coordinates.homogeneous T b)

theorem lifted_length : (lifted cs).length = cs.length+1 := by
  rw [lifted,List.length_cons,List.length_map]

theorem equations_length : (equations ts T b).length = ts.length := List.length_map _

theorem lifted_values (z : ZMod p × V) :
    values (lifted cs) z = z.1.val :: values cs z.2 := by
  simp only [values,lifted,List.map_cons,List.map_map]
  rfl

theorem lifted_row (z : ZMod p × V) :
    row (lifted cs) z =
      Codec.nat.put (cs.length+1) ++ (Codec.nat.put z.1.val ++ fields (values cs z.2)) := by
  rw [row,lifted_values]
  simp only [Codec.list,List.length_cons,values,List.length_map,List.flatMap_cons,fields]

theorem equation_row (z : ZMod p × V) :
    row (equations ts T b) z = row ts (T z.2 - z.1 • b) := by
  simp only [row,values,equations,List.map_map]
  rfl

theorem equation_start :
    row (equations ts T b) (1,0) = row ts (-b) := by
  rw [equation_row,map_zero,one_smul,zero_sub]

theorem equation_images :
    rows (equations ts T b) (xs.map (LinearMap.inr (ZMod p) (ZMod p) V)) =
      rows ts (xs.map T) := by
  rw [rows,rows,List.map_map,List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro x _
  change values (equations ts T b) (0,x) = values ts (T x)
  have eq : T x - (0 : ZMod p) • b = T x := by rw [zero_smul,sub_zero]
  simp only [values,equations,List.map_map,Function.comp_def,LinearMap.comp_apply]
  exact congrArg (values ts) eq

theorem solution_table (a : Coordinates (ZMod p) V) (d : Coordinates (ZMod p) W) :
    retained (equations d.tests T b) a.augmented = a.solutionRows d T b := by
  simp only [retained,tests,equations,List.map_map,Coordinates.solutionRows]
  rfl

end GI.RAM.Quartic.Elimination
