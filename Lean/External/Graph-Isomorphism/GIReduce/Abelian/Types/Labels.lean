module

public import GITheory.Abelian.Types.Center
public import GIReduce.Vector.Affine.Principal.LayerRows

@[expose] public section

/-!
# Listing the isotypic components from generators

Two centralizer calculations over the original prime field give coordinates
on the center of the commutant. Splitting that reduced commutative algebra
gives the labels without enumerating vectors or subgroups.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

abbrev Labels := Index N.action (listGroup s)

def commRows : List (End (ZMod p) N.V) := (N.restrict s).commutingRows

theorem commRows_span :
    rowSpan (ZMod p) (commRows N s) = (N.action.intertwiners (listGroup s)).toSubmodule := by
  refine (N.restrict s).commutingRows_span.trans ?_
  exact congrArg Subalgebra.toSubmodule (N.action.intertwiners_subgroup
    (H := listGroup s) (N.restrict s).action (fun _ => rfl))

def splitRows := Matrix.central N.coords.endomorphisms (commRows N s) (commRows N s)

theorem splitRows_span :
    rowSpan (ZMod p) (splitRows N s) = (center N.action (listGroup s)).toSubmodule := by
  ext T
  rw [splitRows,Matrix.central_iff,commRows_span]
  exact (mem_center _ _ T).symm

def data : Coordinates (ZMod p) (center N.action (listGroup s)) :=
  Matrix.data N.coords.endomorphisms (splitRows N s) _ (splitRows_span N s)

theorem widths : (data N s).gens.length ≤ N.width^2 ∧ (data N s).tests.length ≤ N.width^2 := by
  have h := Matrix.data_lengths N.coords.endomorphisms (splitRows N s) _ (splitRows_span N s)
  have he := N.coords.end_lengths
  have hx : N.coords.endomorphisms.tests.length ≤ N.width^2 := by
    rw [he.2,sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  refine ⟨h.1.le.trans ?_,h.2.le.trans hx⟩
  rw [splitRows,(Matrix.lengths _ _ _).2]
  change (N.restrict s).commutingRows.length ≤ _
  rw [Frame.commutingRows,(Matrix.lengths _ _ _).2]
  exact he.1.le.trans (by rw [sq]; exact Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))

theorem finite_center : Finite (center N.action (listGroup s)) := by
  have := finite_commutant N.action (listGroup s)
  exact Finite.of_injective _ forget_injective

@[instance_reducible] def labelEq : DecidableEq (Labels N s) :=
  let _ := (data N s).decEq
  Function.Injective.decidableEq (centerEquiv N.action (listGroup s)).symm.injective

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)

def roster : List (Labels N s) := by
  let _ := (data N s).decEq
  have := finite_center N s
  have := normalized_reduced (center_normalized N.action (listGroup s)) hs hn
  exact (labels (data N s)).map ofCenter

theorem roster_full (a : Labels N s) : a ∈ roster N s hs hn := by
  let _ := (data N s).decEq
  have := finite_center N s
  have := normalized_reduced (center_normalized N.action (listGroup s)) hs hn
  exact List.mem_map.mpr ⟨toCenter a,labels_full _ _,rfl⟩

theorem roster_size : (roster N s hs hn).length ≤ N.width^2 := by
  let _ := (data N s).decEq
  have := finite_center N s
  have := normalized_reduced (center_normalized N.action (listGroup s)) hs hn
  rw [roster,List.length_map]
  exact (labels_length _).trans (widths N s).2

@[instance_reducible] def labelType : Fintype (Labels N s) :=
  let _ := labelEq N s
  Fintype.ofList (roster N s hs hn) (roster_full N s hs hn)

end GI.Vector.Affine.Frame.Types
