module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Table
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Reached
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Core

@[expose] public section

/-!
# A synchronized top table fits the ordinary comparison budget

Encode the shortened generator lists at the joint permutation degree.
The top order uses the reached path directly, including the case of a
trivial original top. No intermediate ordinary frame is required.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

open GI.Bound GI.Simple GI.Faithful.Ordinary.Frame.Stage

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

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

theorem table_width (a : ℕ) (p : Monomial) (j : Internal d) :
    (p.eval (Scales.mk d).P j.measure)^39 ≤
      (Raised.width a p).eval (Scales.mk d).P j.measure := by
  rw [Raised.width,Monomial.substitute_eval,inputPower,Monomial.substitute_eval,
    show ∀ n, (Monomial.mk 0 8).eval (Scales.mk d).P n = n^8 by simp [Monomial.eval],
    degree_eval]
  rw [← pow_mul]
  have hp := p.pos (Scales.mk d).P_pos ((by decide : 0 < 16).trans_le j.min_measure)
  exact (Nat.pow_le_pow_right hp (by unfold sparseExponent; omega :
    39 ≤ sparseExponent a 0 * 8)).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Scales.mk d).P_pos) _)

variable (a : FullAttachment R t e) (S : Core t hd k)
    (paths : Mixed.Budget t e) (h : a.gate)

abbrev projectedTop := a.parent.problem.projectNumbered a.system

abbrev projectedTable :=
  a.parent.problem.projectInput a.system a.cells (AttachmentOrder.number (I := a.labels)) h.1

include S paths in
theorem projectedMeasure :
    (a.projectedTable h).measure a.projectedTop ≤
      (Matching.packet (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).P j.measure := by
  have hl := j.min_measure.trans (paths.self_raised R).measure
  have hs := a.domain_bound S.models S.estimates paths
  have hi : (a.projectedTable h).rows ≤ a.parent.top + Fintype.card a.labels :=
    Nat.le_add_left _ _
  rw [Matching.packet_eval]
  exact (table_measure a.projectedTop (a.projectedTable h) hl hs hi
    (a.parent.problem.projectNumbered_short a.system)
    (a.parent.problem.projectInput_short a.system a.cells _ h.1)).trans
      (Nat.pow_le_pow_left ((Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le hl)
        (by decide : 2 ≤ 39)).trans (table_width _ _ _)) 14)

end GI.Faithful.Ordinary.Frame.Quartic.FullAttachment
