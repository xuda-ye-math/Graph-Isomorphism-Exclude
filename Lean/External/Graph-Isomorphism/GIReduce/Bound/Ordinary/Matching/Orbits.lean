module

public import GIReduce.Bound.Ordinary.Matching.Data
public import GIReduce.Table.Entries

@[expose] public section

/-!
# A quotient table for a correlated matching request

The representative is absorbed into the target string. Nonuniform
source orbits still permit a filter. Uniformity is tested only on a
generating list of the actual projection kernel.
-/

namespace GI.Faithful.Ordinary.Matching.Problem

open GI.Tables.Fixed
open GI.Faithful.Rows

variable {G : Type} [Group G] {d m s n : ℕ} (x : Problem d m s n G)

def restricted := x.action.comap x.L.subtype

def layer : OrbitLayer x.restricted x.projection.ker :=
  OrbitLayer.build x.restricted x.kernelList x.kernel_eq

def induced := down x.projection x.pick x.pick_spec x.layer

def shifted (i : Fin n) := x.target (x.action.act i x.coset.rep)

def table : Tables.Input x.Q :=
  Tables.string x.numbered x.induced (histogram x.layer x.source)
    (histogram x.layer x.shifted)

theorem rows_le : x.table.rows ≤ n := x.layer.count_le

theorem table_exact : x.table.solutions =
    candidate x.projection x.pick x.pick_spec x.layer x.source x.shifted :=
  Tables.string_solutions _ _ _ _

def Uniform := x.projection.ker ≤ x.restricted.colorStabilizer x.source

def uniformTest : Bool :=
  x.kernelList.all fun g => (List.finRange n).all fun i =>
    decide (x.source i = x.source (x.restricted.act i g))

theorem uniformTest_iff : x.uniformTest = true ↔ x.Uniform := by
  rw [Uniform,← x.kernel_eq,listGroup,Subgroup.closure_le]
  simp only [uniformTest,List.all_eq_true,List.mem_finRange,forall_true_left,
    decide_eq_true_eq]
  exact ⟨fun h _ hg => (x.restricted.mem_colorStabilizer _ _).mpr (h _ hg),
    fun h g hg => (x.restricted.mem_colorStabilizer _ _).mp (h hg)⟩

def MatchesAt (g : G) := ∀ i, x.source i = x.target (x.action.act i g)

theorem sound_filter (g : x.L) (h : x.MatchesAt (g.val * x.coset.rep)) :
    x.projection g ∈ x.table.solutions := by
  rw [x.table_exact]
  apply necessary
  intro i
  rw [h i,x.action.act_mul]
  rfl

theorem uniform_match (hu : x.Uniform) (g : x.L) :
    x.projection g ∈ x.table.solutions ↔ x.MatchesAt (g.val * x.coset.rep) := by
  rw [x.table_exact,exact_test _ _ _ _ _ _ hu]
  simp only [MatchesAt,shifted,restricted,RightAction.comap_act,Subgroup.subtype_apply,
    x.action.act_mul]

end GI.Faithful.Ordinary.Matching.Problem
