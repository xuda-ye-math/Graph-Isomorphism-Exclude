module

public import GIReduce.Bound.LogSquared.Equations.Head
public import GIReduce.Bound.LogSquared.Synchronized.Reach

@[expose] public section

/-!
# Fitting the projected request at the joint top in the original budget
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.FullAttachment
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary Track Focused
variable {d e w u n l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    (a : FullAttachment R e)
private theorem table_measure {G : Type} [Group G] {s L : ℕ}
    (M : Numbered d s G) (x : Tables.Input G) (hl : 16 ≤ L) (hs : s ≤ L)
    (hi : x.rows ≤ s) (hg : M.gens.length ≤ s^2)
    (hc : ∀ i j c, x.cell i j = some c → c.generators.length ≤ s^2) :
    x.measure M ≤ (L^2)^14 := by
  have hm := hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) L)
  have lb := (by decide : 2 ≤ 16).trans hl
  have us : s+1 ≤ L^2 := Tables.Size.plus lb (Tables.Size.one hs)
    (Tables.Size.one ((by decide : 1 ≤ 2).trans lb))
  apply Tables.Size.packet _ hm us ((Nat.succ_le_succ hi).trans us)
  · simpa only [Tables.Input.packet,List.length_map] using hg.trans (Nat.pow_le_pow_left hs 2)
  intro i j c he
  change (x.cell i j).map (GeneratorCoset.project M.action) = some c at he
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp he
  change (b.generators.map M.action).length ≤ _
  rw [List.length_map]
  exact ((hc i j b hb).trans (Nat.pow_le_pow_left hs 2)).trans (Nat.le_self_pow (by decide) _)

variable (h : a.gate) (main : GI.CFSG) (U : Early.Space R c l t n e)
    (T : TablesAt R c l t n work calls)

abbrev projectedTop := a.parent.problem.projectNumbered a.system
abbrev projectedTable :=
  a.parent.problem.projectInput a.system a.cells (AttachmentOrder.number (I := a.labels)) h.1

include main U in
theorem fits : (a.projectedTable h).measure a.projectedTop ≤ n := by
  have hl := j.min_measure.trans (Cost.room j e)
  have hi : (a.projectedTable h).rows ≤ a.parent.top + Fintype.card a.labels :=
    Nat.le_add_left _ _
  have hh := table_measure a.projectedTop (a.projectedTable h) hl (a.domain_bound main) hi
    (a.parent.problem.projectNumbered_short a.system)
    (a.parent.problem.projectInput_short a.system a.cells _ h.1)
  have hp : Cost.extent j e ≤ Early.degree j e :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)).trans
      (Nat.le_self_pow (by unfold Rows.lengthPower Marks.exponent; omega) _)
  rw [← pow_mul] at hh
  exact hh.trans ((Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le hl)
    (by decide : 2*14 ≤ 42)).trans ((Nat.pow_le_pow_left hp 42).trans U.packets))

def table : Focused.Match R c l t work calls (a.parent.top + Fintype.card a.labels)
    (a.projectedTable h) :=
  let D := Equations.head a.projectedTop (Early.letters R)
  T D.split _ (a.fits h main U)
    ((Selected.capacity main a.visible_reached U le_rfl).fits D _ (a.fits h main U))

end GI.LogSquared.Wide.VectorEntry.FullAttachment
end
