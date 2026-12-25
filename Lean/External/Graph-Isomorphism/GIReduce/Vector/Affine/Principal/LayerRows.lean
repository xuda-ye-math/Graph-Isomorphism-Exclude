module

public import GIReduce.Vector.Affine.Principal.Adjoin

@[expose] public section

/-!
# Constructing and inspecting a layer center

All row lists are computed by multiplication, saturation and kernel
elimination. No elements of the permutation group or field extension
are enumerated in order to construct these coordinates.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

variable (N) (s : List N.G)

def operatorRows :=
  let a := N.action.opCoordinates N.gens N.coords N.generated
  a.gens.map N.action.operators.val.toLinearMap

theorem operatorRows_span :
    rowSpan (ZMod p) N.operatorRows = N.action.operators.toSubmodule :=
  Matrix.data_span _

def commutingRows :=
  let a := N.coords.endomorphisms
  Matrix.central a a.gens N.operatorRows

theorem commutingRows_span :
    rowSpan (ZMod p) N.commutingRows = (N.action.intertwiners ⊤).toSubmodule := by
  ext T
  rw [commutingRows,Matrix.central_iff,N.coords.endomorphisms.spans,N.operatorRows_span,
    and_iff_right Submodule.mem_top]
  change (∀ W ∈ N.action.operators, W*T = T*W) ↔ T ∈ N.action.intertwiners ⊤
  rw [N.action.intertwines_iff]
  constructor
  · exact fun h g _ => h _ (N.action.act_mem g)
  · intro h
    have hc : N.action.operators ≤ Subalgebra.centralizer (ZMod p) {T} := by
      apply Algebra.adjoin_le
      rintro _ ⟨g,rfl⟩
      apply (Subalgebra.mem_centralizer_iff _).mpr
      rintro _ rfl
      exact (h g (Subgroup.mem_top _)).symm
    exact fun W hw => ((Subalgebra.mem_centralizer_iff _).mp (hc hw) T rfl).symm

theorem layer_eq :
    N.action.layerAlgebra (listGroup s) =
      N.action.intertwiners ⊤ ⊔ (N.restrict s).action.operators := by
  refine le_antisymm (Algebra.adjoin_le ?_) (sup_le (N.action.layer_contains _) ?_)
  · rintro T (ht | ⟨g,rfl⟩)
    · exact (show N.action.intertwiners ⊤ ≤ _ from le_sup_left) ht
    · exact (show (N.restrict s).action.operators ≤ _ from le_sup_right)
        ((N.restrict s).action.act_mem g)
  · apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact N.action.layer_mem g.property

def layerRows :=
  Matrix.adjoin N.coords.endomorphisms (List.append N.commutingRows (N.restrict s).operatorRows)

theorem layerRows_span :
    rowSpan (ZMod p) (N.layerRows s) = (N.action.layerAlgebra (listGroup s)).toSubmodule := by
  rw [layerRows,Matrix.adjoin_span,N.layer_eq]
  exact congrArg Subalgebra.toSubmodule (Matrix.adjoin_two _ _ N.commutingRows_span (N.restrict s).operatorRows_span)

def centerRows :=
  let xs := N.layerRows s
  Matrix.central N.coords.endomorphisms xs xs

theorem centerRows_span :
    rowSpan (ZMod p) (N.centerRows s) = (N.action.layerCenter (listGroup s)).toSubmodule := by
  ext T
  rw [centerRows,Matrix.central_iff,N.layerRows_span]
  exact (N.action.layer_center_iff _ T).symm

def centerData : Coordinates (ZMod p) (N.action.layerCenter (listGroup s)) :=
  Matrix.data N.coords.endomorphisms (N.centerRows s) _ (N.centerRows_span s)

theorem centerData_sizes :
    (N.centerData s).gens.length ≤ N.width^2+1 ∧
    (N.centerData s).tests.length ≤ N.width^2 := by
  have h := Matrix.data_lengths N.coords.endomorphisms (N.centerRows s) _ (N.centerRows_span s)
  have hx : N.coords.endomorphisms.tests.length ≤ N.width^2 := by
    rw [N.coords.end_lengths.2,sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  refine ⟨h.1.le.trans ?_,h.2.le.trans hx⟩
  exact (Matrix.lengths _ _ _).2.le.trans
    ((Matrix.adjoin_length _ _).trans (Nat.add_le_add_right hx _))

def inspectLayer [DecidableEq P] [(listGroup s).Normal] (hs : N.action.Simple)
    (hn : 0 < N.dimension) : N.Inspection (N.action.layerCenter (listGroup s)) :=
  inspectCenter (N.action.layer_center_normal _) (N.centerData s)
    (N.action.layer_center_contains _ (N.commutant_field hs hn)) hs hn

end GI.Vector.Affine.Frame
