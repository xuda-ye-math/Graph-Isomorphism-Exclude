module

public import GIReduce.Bound.LogSquared.Chief.Step
public import GITheory.LogSquared.ShortClass.Kernel
public import GITheory.LogSquared.ShortClass.Select

@[expose] public section

/-!
# A compact conjugation action for a listed factor

Compute the smallest nonidentity class inside one simple factor.
Schreier search in the full group generates its actual orbit. Its
size satisfies both the old enumeration bound and the new domain
bound. The enumeration bound is used for compatibility only.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Simple GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Joint
variable {J : TopBase d} {L H : Slice J} (w : PerfectStep L H) (v : w.context.Seed)

def table : List v.T := (List.finRange v.order).map v.number.symm

theorem full (x : v.T) : x ∈ table w v :=
  List.mem_map.mpr ⟨v.number x,List.mem_finRange _,v.number.symm_apply_apply _⟩

def smallAction (h : v.order ≤ (Scales.mk d).P ^ sparseExponent a 0) : w.Action a :=
  letI := v.number.decidableEq
  letI := ChiefStep.section_normal (B := L.group) (U := H.group)
  let x := ShortClass.choose (table w v) (Sparse.marker v.number) (table w v)
  have hx : x ≠ 1 := ShortClass.valid _ (Sparse.nontrivial v.number) _
  let R := ShortClass.rows (conjugation v.split) x hx v.number ⟨0,v.positive⟩
    (L.cover.generators.map L.cover.project) L.cover.generators_project
  ⟨R.points.length,R.action.toPerm,
    ShortClass.kernel v.split x hx v.number ⟨0,v.positive⟩ _ L.cover.generators_project w.chief.section_minimal,fun he =>
    (ShortClass.size (conjugation v.split) x hx v.number ⟨0,v.positive⟩ _ L.cover.generators_project).trans (Nat.mul_le_mul (w.count_le v.split he) h)⟩

theorem small_degree (main : CFSG) (h : v.order ≤ (Scales.mk d).P ^ sparseExponent a 0)
    (he : J.cyclicLifts = []) :
    (smallAction w v h).n ≤ J.logIndex * d ^ ShortClass.degreePower := by
  let _ := v.number.decidableEq
  let _ := ChiefStep.section_normal (B := L.group) (U := H.group)
  have hx := ShortClass.selected (table w v) main (w.embeds_seed v) (full w v) (Sparse.marker v.number)
  exact (ShortClass.size_orbit (conjugation v.split) _
    (ShortClass.valid _ (Sparse.nontrivial v.number) (table w v)) v.number ⟨0,v.positive⟩
    _ L.cover.generators_project).trans (Nat.mul_le_mul (w.count_le v.split he) hx)

end GI.LogSquared.Chief
