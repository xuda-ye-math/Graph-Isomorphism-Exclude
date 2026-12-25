module

public import GIReduce.Vector.Homogeneous.Enumeration.Nonprincipal
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Direct
public import GITheory.Bound.Enumeration.Scale
public import GIReduce.Vector.Affine.SingleExponential.Rows

@[expose] public section

/-!
# Direct transport at the enumeration scale

A successful shorter search visits exactly the same candidate words as
the search with a larger cutoff. Hence the existing local ledger, including
the count of visits before duplicate removal, has a smaller upper bound.
-/

namespace GI.Vector.Affine.Orbit

open GI.Tables.Bounded

theorem visits_unique {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}
    {x : X} {s l r a : List G} {c d f g : ℕ}
    (h : search ρ x s c f a = some l) (k : search ρ x s d g a = some r) :
    visits ρ x s c f a = visits ρ x s d g a := by
  induction f generalizing g a with
  | zero => contradiction
  | succ f ih =>
    cases g with
    | zero => contradiction
    | succ g =>
      rw [search] at h k
      rw [visits, visits]
      by_cases ht : (expandOnce ρ x s a).length ≤ a.length
      · rw [ite_eq_left ht,ite_eq_left ht]
      rw [ite_eq_right ht] at h k
      rw [ite_eq_right ht,ite_eq_right ht]
      by_cases hc : (expandOnce ρ x s a).length ≤ c
      · rw [ite_eq_left hc] at h
        rw [ite_eq_left hc]
        by_cases hd : (expandOnce ρ x s a).length ≤ d
        · rw [ite_eq_left hd] at k
          rw [ite_eq_left hd,ih h k]
        rw [ite_eq_right hd] at k
        contradiction
      rw [ite_eq_right hc] at h
      contradiction

end GI.Vector.Affine.Orbit

namespace GI.Vector.Homogeneous.Terminal.Nonprincipal.Enumeration

open GI.Faithful GI.Tables GI.Bound GI.Enumeration
open GI.Vector.Affine.Job.Seed

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Affine.Frame.{0,0} p P d} {x : Affine.Job M}
    (w : x.Seed) (main : GI.CFSG.Factors)
    (hs : M.action.Simple) (hn : ¬ Affine.Principal M.action x.f)

def directPrice : Monomial := ⟨20282 * 31,31⟩

set_option exponentiation.threshold 21000 in
include main in
theorem cell_priced (hz : M.Bounds n) (i : w.Index) :
    (Rows.build w hs hn).cellCost i ≤ (workScale d ^ 20282 * n)^19 := by
  let := w.componentEq i
  have old : Bounded.representatives (w.localAction i) 0 (w.localGens i) (GI.Quartic.workScale d) =
      some (w.directRow hs hn i).words := by
    unfold directRow
    exact (Option.some_get _).symm
  have eq := Affine.Orbit.visits_unique old (w.enumeration_row i main hs hn)
  unfold Rows.cellCost
  rw [eq]
  have h₁ := (by decide : 1 ≤ 16).trans hz.large
  have hx : n ≤ (workScale d ^ 20282) * n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (work_pos d))
  have h₂ := ((by decide : 2 ≤ 16).trans hz.large).trans hx
  have hone := Size.one (h₁.trans hx)
  have hc := Size.one (Nat.le_mul_of_pos_right ((workScale d ^ 20282)) h₁)
  have hw := Size.one ((w.enumeration_length i main hs hn).trans (Nat.le_mul_of_pos_right ((workScale d ^ 20282)) h₁))
  have hp := Nat.pow_le_pow_left (hz.degree.trans (Nat.pow_le_pow_left hx 6)) 2
  rw [← pow_mul] at hp
  have hg := (w.localGens_length i).trans hp
  have ht := Size.mul (Size.one h₂) hg
  have hr := Affine.Orbit.visits_bound (w.localAction i) 0 (w.localGens i)
    ((workScale d ^ 20282)) ((workScale d ^ 20282)) [1] (Nat.succ_le_succ (Nat.zero_le _))
  have hv := hr.trans (Size.mul hc (Size.mul (Size.plus h₂ hc hone) (Size.plus h₂ hone ht)))
  exact Size.plus h₂ (Size.plus h₂ hv (Size.plus h₂ hw (Size.mul hw ht)))
    (Size.plus h₂ (Size.plus h₂ hone hg) hp)

set_option exponentiation.threshold 21000 in
include main in
theorem priced (hz : M.Bounds n) :
    (Rows.build w hs hn).cost ≤ directPrice.eval (workScale d) n := by
  rw [directPrice,Monomial.eval,Nat.pow_mul]
  change _ ≤ ((workScale d ^ 20282))^31 * n^31
  rw [← Nat.mul_pow]
  have hx : n ≤ (workScale d ^ 20282) * n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (work_pos d))
  have hw := (w.row_bound hs hn).trans (hz.dimension.trans (Nat.pow_le_pow_left hx _))
  apply le_trans _ (Size.mul hw (Size.mul hw (le_refl (((workScale d ^ 20282) * n)^19))))
  have hc (i : w.Row) :=
    Nat.mul_le_mul_left w.points.length (cell_priced w main hs hn hz (w.index.symm i))
  simpa only [Rows.cost,Finset.sum_const,Finset.card_univ,Affine.Job.Seed.Row,Fintype.card_fin,
    smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)

/-- Only the short cutoff is inspected. The older allowance remains an
upper bound for the work of any screen. -/
def screenCharge (n : ℕ) {m : ℕ} (o : x.Screen m) :=
  M.orbitFee (projectedCap d n) + M.originFee + (o.rounds + o.sections)

omit [DecidableEq P] in
theorem screen_priced (hd : 5 ≤ d) (hz : M.Bounds n) {m : ℕ} (o : x.Screen m) :
    screenCharge n o ≤ scanPrice.eval (workScale d) n := by
  apply le_trans _ (scanPrice.monotone (old_work_le hd) le_rfl)
  change _ ≤ (Scales.mk d).F ^ 30 * n ^ 30
  rw [← Nat.mul_pow]
  have hx : n ≤ projectedCap d n := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h₂ := ((by decide : 2 ≤ 16).trans hz.large).trans hx
  have hP := Nat.pow_le_pow_left (hz.degree.trans (Nat.pow_le_pow_left hx 6)) 2
  rw [← pow_mul] at hP
  have hr := o.length.trans hP
  have ht := o.bound.trans (Size.mul hr (Size.plus h₂ hP (Size.one (by omega : 1 ≤ projectedCap d n))))
  exact Size.plus h₂ (Size.plus h₂ (Affine.Frame.orbit_fee hz) (Affine.Frame.origin_fee hz))
    (Size.plus h₂ hr ht)

omit [DecidableEq P] in
theorem scan_priced (hd : 5 ≤ d) (hz : M.Bounds n) (o : x.Screen (projectedCap d n)) :
    scanFee o ≤ scanPrice.eval (workScale d) n :=
  screen_priced hd hz o

def directTail (wp wt : Monomial) : Monomial := wp.plus (directPrice.plus wt)

def directWork (wp wt : Monomial) : Monomial := scanPrice.plus (directTail wp wt)

section Charge

variable [method : Policy d]

def tableCharge (n : ℕ) :=
  match method.charts with
  | none => (Rows.build w hs hn).cost
  | some _ => directPrice.eval (Scales.mk d).W n

include main in
theorem table_priced (hd₀ : 5 ≤ d) (hz : M.Bounds n) :
    tableCharge w hs hn n ≤ directPrice.eval (workScale d) n := by
  unfold tableCharge
  cases method.charts with
  | none => exact priced w main hs hn hz
  | some => exact directPrice.monotone ((Scales.mk d).W_le_F.trans (old_work_le hd₀)) le_rfl

end Charge

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {wp cp wt ct : Monomial}

variable [method : Policy d]

noncomputable def simpleDirect (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (i : Subframe N μ M) (hz : M.Bounds n) (hs : M.action.Simple)
    (A : ∀ v : M.VectorPair, Stage d n r (Relative.presentation N) μ v.Good
      (wp.eval (workScale d) n) (cp.eval (Scales.mk d).P n))
    (x : Affine.Job M) :
    Stage d n r (Relative.presentation N) μ x.Good
      ((directWork wp wt).eval (workScale d) n) ((simpleCalls cp ct).eval (Scales.mk d).P n) := by
  let o := x.screen (Ordinary.Elementary.scanCap d n) hs
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have hw := Monomial.plus_eval wp (directPrice.plus wt) (work_pos d) h₂
  have hc := Monomial.plus_eval cp ct (Scales.mk d).P_pos h₂
  have total := Monomial.plus_eval scanPrice (directTail wp wt) (work_pos d) h₂
  refine Stage.widen (Stage.charge ?_ (screenCharge n o))
    ((Nat.add_le_add (screen_priced hd hz o) le_rfl).trans total) le_rfl
  cases o.out with
  | inl z =>
    exact (Stage.done z.answer ⟨z.correct,z.short⟩).widen (Nat.zero_le _) (Nat.zero_le _)
  | inr z =>
    obtain ⟨z,hl⟩ := z
    cases z with
    | linear v hv =>
      have cap : 0 < Ordinary.Elementary.scanCap d n :=
        Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ((by decide : 0 < 16).trans_le hz.large)
      obtain ⟨h₁,h₂⟩ := hl.down.moving cap v hv
      let y : M.VectorPair := ⟨v,x.target+v,h₁,h₂⟩
      refine ((A y).weaken ?_).widen ((Nat.le_add_right _ _).trans hw)
        ((Nat.le_add_right _ _).trans hc)
      exact fun _ hy => ⟨hy.1.trans (x.linear_fiber hv).symm,hy.2⟩
    | perfect w hn =>
      let t := T i hz (w.selectedTable hs hn)
        (w.selected_visible hs hn (μ.comp i.into) i.fixed) (w.selected_measure hs hn hz)
      have hpair := Monomial.plus_eval directPrice wt (work_pos d) h₂
      refine ((t.weaken ?_).charge (tableCharge w hs hn n)).widen
        (((Nat.add_le_add (table_priced w main hs hn hd hz) le_rfl).trans hpair).trans
          ((Nat.le_add_left _ _).trans hw)) ((Nat.le_add_left _ _).trans hc)
      exact fun _ hy => w.selected_good hs hn hy

end GI.Vector.Homogeneous.Terminal.Nonprincipal.Enumeration
