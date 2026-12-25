module

public import GIReduce.Auxiliary.Common.Preimage
public import GITheory.Auxiliary.Residue.Rule

@[expose] public section

/-!
# Testing universal success on a family of subspaces

Before solving a transporter, inspect the identity and a generating
list. When they pass, the identity identifies each source and target,
and every generator belongs to the pointwise stabilizer of the tuple.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
open GI.Position.Batches GI.Auxiliary.Common GI.FiniteAlgebra.Transport
variable {G : Type*} [Group G]

namespace Rows

variable [DecidableEq F] (a : Coordinates F D) (ρ : LinearRight F G D)

def includesRows (xs ys : List D) (g : G) : Bool :=
  xs.all fun x => (Fiber.tests a (ρ.act g) ys).all fun t => decide (t x = 0)

theorem includes_iff (xs ys : List D) (g : G) :
    includesRows a ρ xs ys g = true ↔
      ρ.subspaces.act (rowSpan F xs) g ≤ rowSpan F ys := by
  rw [includesRows,LinearRight.subspaces_act,Submodule.map_le_iff_le_comap,rowSpan,
    Submodule.span_le,List.all_eq_true]
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h x hx => (Fiber.test_iff _ _ _ _).mp (h x hx),
    fun h x hx => (Fiber.test_iff _ _ _ _).mpr (h hx)⟩

def eqRows (xs ys : List D) (g : G) : Bool :=
  includesRows a ρ xs ys g && includesRows a ρ ys xs g⁻¹

theorem eq_iff (xs ys : List D) (g : G) :
    eqRows a ρ xs ys g = true ↔
      ρ.subspaces.act (rowSpan F xs) g = rowSpan F ys := by
  rw [eqRows,Bool.and_eq_true,includes_iff,includes_iff]
  refine ⟨fun ⟨h,k⟩ => le_antisymm h ?_,fun h =>
    ⟨h.le,((ρ.subspaces.act_eq_iff _ _ _).mp h).le⟩⟩
  have hm := Submodule.map_mono (f := ρ.act g) k
  rw [← LinearRight.subspaces_act,ρ.subspaces.inv_act] at hm
  exact hm

variable {r : ℕ} (xs ys : Fin r → List D)

def works (g : G) := ∀ i, ρ.subspaces.act (rowSpan F (xs i)) g = rowSpan F (ys i)

def accepts (gs : List G) : Bool :=
  (1 :: gs).all fun g => (List.finRange r).all fun i => eqRows a ρ (xs i) (ys i) g

theorem accepts_iff {gs : List G} (h : listGroup gs = ⊤) :
    accepts a ρ xs ys gs = true ↔ ∀ g, works ρ xs ys g := by
  simp only [accepts,List.all_eq_true,List.mem_finRange,true_implies,eq_iff]
  refine ⟨fun ha g i => ?_,fun ha g _ => ha g⟩
  have he : rowSpan F (xs i) = rowSpan F (ys i) :=
    (ρ.subspaces.act_one _).symm.trans (ha 1 (List.mem_cons_self) i)
  have hk : listGroup gs ≤ ρ.subspaces.stabilizer (rowSpan F (xs i)) := by
    rw [listGroup,Subgroup.closure_le]
    exact (fun x hx => (ha x (List.mem_cons_of_mem 1 hx) i).trans he.symm)
  rw [h] at hk
  exact ((ρ.subspaces.mem_stabilizer _ _).mp (hk (Subgroup.mem_top g))).trans he

end Rows

end GI.Auxiliary.Residue
