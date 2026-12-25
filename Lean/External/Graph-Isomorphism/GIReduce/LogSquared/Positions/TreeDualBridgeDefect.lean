module

public import GIReduce.LogSquared.Positions.TreeDualBridgeRows
public import GIReduce.LogSquared.Positions.TreeDualNext

@[expose] public section

/-! # Axis differences fill the kernel of inflation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Function Subgroup
open scoped _root_.Classical
open GI.LogSquared.Models
variable {I P : Type} [Group P] [Fintype I] [DecidableEq I]
    {T : I → Type} [∀ i, Group (T i)] {p r : ℕ} (d : ∀ i, Piece (T i) p r)
    (v : ∀ i, T i → (d i).tag.pair.position)
    (hv : ∀ i x, (d i).tag.pair.simple (v i x) = x)
    (sites : CoverTable I) (labels : ∀ i, CoverTable (d i).tag.pair.position)

def axisCorrection (i : I) (x : (d i).tag.pair.position) :=
  x * (v i ((d i).tag.pair.simple x))⁻¹

omit [Fintype I] [DecidableEq I] in
include hv in
theorem axisCorrection_simple (i : I) (x : (d i).tag.pair.position) :
    (d i).tag.pair.simple (axisCorrection d v i x) = 1 := by
  rw [axisCorrection,map_mul,map_inv,hv,mul_inv_cancel]

omit [Fintype I] [DecidableEq I] in
include hv in
theorem axisCorrection_hit (i : I) (x : (d i).tag.pair.position)
    (hx : (d i).tag.pair.simple x = 1) :
    axisCorrection d v i (x * v i 1) = x := by
  rw [axisCorrection,map_mul,hx,hv,one_mul,mul_inv_cancel_right]

def residual (i : I) (x : (d i).tag.pair.position) :
    ∀ j, (d j).tag.pair.position := Pi.mulSingle i (axisCorrection d v i x)

def residuals := sites.rows.flatMap fun i => (labels i).rows.map (residual d v i)

include hv in
theorem residuals_eq :
    listGroup (residuals d v sites labels) =
      (Paired.joint (fun i => (d i).tag.pair)).ker := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · intro x hx
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
    apply MonoidHom.mem_ker.mpr
    funext j
    change (d j).tag.pair.simple (residual d v i y j) = 1
    unfold residual
    by_cases e : j = i
    · subst j
      rw [Pi.mulSingle_eq_same,axisCorrection_simple d v hv]
    rw [Pi.mulSingle_eq_of_ne e,map_one]
  intro x hx
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  have h : (d i).tag.pair.simple (x i) = 1 := congrFun (MonoidHom.mem_ker.mp hx) i
  apply Subgroup.subset_closure
  refine List.mem_flatMap.mpr ⟨i,sites.all i,List.mem_map.mpr
    ⟨x i * v i 1,(labels i).all _,?_⟩⟩
  rw [residual,axisCorrection_hit d v hv i _ h]

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
