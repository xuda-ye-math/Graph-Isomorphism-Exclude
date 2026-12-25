module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Dispatch
public import GIReduce.Vector.Homogeneous.Enumeration.NonprincipalDirect

@[expose] public section

/-!
# Affine descent with enumeration work and short requests

Count one internal operation for each cut or simple leaf. The bottom
stabilizer uses the original denominator test, so all lifted requests
remain on the original cover. Every simple leaf uses the same two
work bounds, independent of its current dimension.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Descent.Enumeration

open GI.Faithful GI.Tables GI.Bound GI.Enumeration GI.FiniteAlgebra
open GI.Vector.Affine.Job.Seed

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {w c wp cp wt ct cp₀ ct₀ : Monomial}

abbrev Simple [DecidableEq P] (N : Affine.Frame.{0,0} p P d) (μ : N.G →* L) (n : ℕ) (r : Rates)
    (w c : Monomial) :=
  ∀ {M : Affine.Frame.{0,0} p P d} (i : Subframe N μ M) (x : Affine.Job M),
    M.Bounds n → 0 < M.dimension → M.action.Simple → i.Silent x →
    Stage d n r (Relative.presentation N) μ x.Good
      (w.eval (workScale d) n) (c.eval (Scales.mk d).P n)

section Price

open GI.FiniteAlgebra.Dispatch.Cost.Power

private theorem extend {B : Base} {a k r : ℕ} [h : Bound B a k] (he : k ≤ r) :
    a ≤ B.value^r :=
  h.bound.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) he)

private theorem costs {B : Base} {z m : ℕ} (hz : z ≤ B.value ^ 40)
    (hm : m ≤ B.value^6) (hn : n ≤ B.value) :
    z + (4*n^12 + 5) + checks m ≤ B.value^256 := by
  let _ : Bound B z 40 := ⟨hz⟩
  let _ : Bound B m 6 := ⟨hm⟩
  let _ := small (B := B) hn
  unfold checks
  apply extend (B := B)
  decide

theorem local_bound (hd : 5 ≤ d) (h : M.Bounds n) :
    node M n ≤ (Monomial.mk 256 256).eval (workScale d) n := by
  have hn : n ≤ workScale d * n := Nat.le_mul_of_pos_left n (work_pos _)
  have hq : M.cutCharge ≤ (workScale d * n)^40 :=
    h.charge.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right n (old_work_le hd)) _)
  change node M n ≤ workScale d ^ 256 * n ^ 256
  rw [← mul_pow]
  exact costs (B := ⟨workScale d*n,h.large.trans hn⟩) hq
    (h.degree.trans (Nat.pow_le_pow_left hn _)) hn

theorem node_bound (hd : 5 ≤ d) (h : M.Bounds n) (w : Monomial) :
    node M n + w.eval (workScale d) n ≤ (rate w).eval (workScale d) n :=
  (Nat.add_le_add_right (local_bound hd h) _).trans
    (Monomial.plus_eval _ _ (work_pos d) ((by decide : 2 ≤ 16).trans h.large))

end Price

variable [DecidableEq P]

section Follow

open GI.FiniteAlgebra.Transport

abbrev Run (N : Affine.Frame.{0,0} p P d) (μ : N.G →* L) (n : ℕ) (r : Rates)
    (w c : Monomial) (x : Affine.Job M) :=
  Stage d n r (Relative.presentation N) μ x.Exact
    (nodes M.dimension * (rate w).eval (workScale d) n)
    (M.dimension * c.eval (Scales.mk d).P n)

variable (i : Subframe N μ M) (x : Affine.Job M) (C : M.Cut)

abbrev Next (n : ℕ) (r : Rates) (w c : Monomial) :=
  ∀ (b : GeneratorCoset M.G), b.generators.length ≤ Nat.card P * Nat.card P →
    μ.ker ≤ (listGroup b.generators).map i.into →
    ∀ h : (x.quotient C).Valid b, Run N μ n r w c (x.checkedResidual C b h)

def follow (hx : i.Silent x) (l : List N.G) (hl : listGroup l = μ.ker)
    (next : Next i x C n r w c) (a : C.upper.Clipped) :
    Stage d n r (Relative.presentation N) μ (fun b => (x.quotient C).Exact a → x.Exact b)
      (nodes C.lower.dimension * (rate w).eval (workScale d) n)
      (C.lower.dimension * c.eval (Scales.mk d).P n) := by
  match he : a.data with
  | none =>
    refine (Stage.done M.reject ?_).widen (Nat.zero_le _) (Nat.zero_le _)
    intro ha
    rw [Affine.Job.Exact,he] at ha
    exact (x.noQuotient C ha.symm).correct
  | some b =>
    have exact_of (ha : (x.quotient C).Exact a) : b.solutions = (x.quotient C).solutions := by
      rw [Affine.Job.Exact,he] at ha
      exact ha
    if h : (x.quotient C).Valid b then
      if h' : i.permits l b.generators then
        let ht := (i.permits_iff l hl _).mp h'
        refine (next b (a.short b he) ht h).map (Affine.Job.liftClipped C b) ?_
        intro z hz ha
        exact x.restored_exact C b h (exact_of ha) z hz
      else
        refine (Stage.done M.reject ?_).widen (Nat.zero_le _) (Nat.zero_le _)
        intro ha
        exact False.elim (h' ((i.permits_iff l hl _).mpr
          ((i.upper C).contains _ (i.upper_silent x hx C) b (exact_of ha))))
    else
      refine (Stage.done M.reject ?_).widen (Nat.zero_le _) (Nat.zero_le _)
      intro ha
      exact False.elim (h (((x.quotient C).valid_iff _).mpr (exact_of ha).le))

end Follow

section Build

variable (hd : 5 ≤ d) (l : Denominator N μ)

def leaf (i : Subframe N μ M) (x : Affine.Job M) (h : M.Bounds n) (hn : 0 < M.dimension)
    (hs : M.action.Simple) (hx : i.Silent x) (A : Simple N μ n r w c) :
    Run N μ n r w c x := by
  let y := A i x h hn hs hx
  refine ((y.map (result := x.Exact) M.clip x.clip_good).charge (node M n)).widen ?_ ?_
  · have hm : 0 < nodes M.dimension := by unfold nodes; omega
    exact (node_bound hd h w).trans (Nat.le_mul_of_pos_left _ hm)
  exact Nat.le_mul_of_pos_left _ hn

def join (i : Subframe N μ M) (x : Affine.Job M) (C : M.Cut) (h : M.Bounds n)
    (hx : i.Silent x) (a : Run N μ n r w c (x.quotient C)) (b : Next i x C n r w c) :
    Run N μ n r w c x := by
  let y := a.bind (result := x.Exact) (follow i x C hx l.gens l.generated b)
  refine (y.charge (node M n)).widen ?_ ?_
  · rw [← node_sum C, Nat.add_mul 1,one_mul,Nat.add_mul]
    exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (node_bound hd h w)) _
  rw [← Nat.add_mul, Nat.add_comm C.upper.dimension, C.sum_eq]

def build (A : Simple N μ n r w c) {M : Affine.Frame.{0,0} p P d}
    (i : Subframe N μ M) (x : Affine.Job M) (h : M.Bounds n)
    (hn : 0 < M.dimension) (hx : i.Silent x) : Run N μ n r w c x := by
  match M.select hn with
  | .inr hs => exact leaf hd i x h hn hs.down hx A
  | .inl C =>
    exact join hd l i x C h hx
      (build A (i.upper C) (x.quotient C) (h.upper C) C.upper_pos (i.upper_silent x hx C))
      fun b hb ht hv =>
        build A (i.lower C b.generators ht) (x.checkedResidual C b hv)
          (h.lower C b.generators hb) C.lower_pos (i.lower_silent x hx C b ht hv)
termination_by M.dimension
decreasing_by
  · exact C.upper_lt
  · exact C.lower_lt

end Build

omit [DecidableEq P] in
theorem work_bound (h : M.Bounds n) (w : Monomial) :
    nodes M.dimension * (rate w).eval (workScale d) n ≤ (work w).eval (workScale d) n := by
  rw [work,Monomial.product_eval]
  apply Nat.mul_le_mul_right
  simpa only [Monomial.eval,pow_zero,one_mul] using node_count h

def affine (hd : 5 ≤ d) (hn : M.Bounds n) (l : Denominator N μ)
    (A : Simple N μ n r w c) (i : Subframe N μ M) (x : Affine.Job M)
    (hp : 0 < M.dimension) (hx : i.Silent x) :
    Stage d n r (Relative.presentation N) μ x.Good
      ((work w).eval (workScale d) n) ((calls c).eval (Scales.mk d).P n) := by
  let a := build hd l A i x hn hp hx
  refine (a.map (result := x.Good) Affine.Frame.Clipped.data ?_).widen
    (work_bound hn w) (calls_bound hn c)
  exact fun z hz => ⟨hz,z.short⟩

def pair (hd : 5 ≤ d) (hn : M.Bounds n) (l : Denominator N μ)
    (A : Simple N μ n r w c) (i : Subframe N μ M) (y : M.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((work w).eval (workScale d) n) ((calls c).eval (Scales.mk d).P n) :=
  (affine hd hn l A i (equation y) y.positive (equation_silent i y)).weaken (equation_good y)

def solve (hd : 5 ≤ d) (hn : N.Bounds n) (h : μ.ker ≤ N.action.left.ker)
    (l : List N.G) (hl : listGroup l = μ.ker) (ls : l.length ≤ Fintype.card P ^ 2)
    (A : Simple N μ n r w c) (y : N.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((work w).eval (workScale d) n) ((calls c).eval (Scales.mk d).P n) :=
  pair hd hn ⟨l,hl,ls⟩ A (Subframe.root N μ h) y

abbrev PrincipalAt (N : Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (n : ℕ) (r : Rates) (wp cp : Monomial) :=
  ∀ {M : Affine.Frame.{0,0} p P d} (_i : Subframe N μ M), M.Bounds n →
    0 < M.dimension → M.action.Simple →
    ∀ y : M.VectorPair, Stage d n r (Relative.presentation N) μ y.Good
      (wp.eval (workScale d) n) (cp.eval (Scales.mk d).P n)

theorem pairedCalls_le (hn : 16 ≤ n)
    (hp : cp.eval (Scales.mk d).P n ≤ cp₀.eval (requestScale d) n)
    (ht : ct.eval (Scales.mk d).P n ≤ ct₀.eval (requestScale d) n) :
    (combinedCalls cp ct).eval (Scales.mk d).P n ≤ (paddedCalls cp₀ ct₀).eval (requestScale d) n := by
  apply (calls_product _ _ (Scales.mk d).P_pos ((by decide : 0 < 16).trans_le hn) _ _).trans
  rw [paddedCalls, Monomial.product_eval, Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp ht)

def directWork (wp wt : Monomial) := work (Nonprincipal.Enumeration.directWork wp wt)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def directScreens (hd : 5 ≤ d) (main : GI.CFSG.Factors) (A : PrincipalAt N μ n r wp cp)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) :
    Simple N μ n r (Nonprincipal.Enumeration.directWork wp wt) (Nonprincipal.simpleCalls cp ct) :=
  fun i x h hn hs _ => Nonprincipal.Enumeration.simpleDirect hd main T i h hs (A i h hn hs) x

def directDispatch (hd : 5 ≤ d) (main : GI.CFSG.Factors) (hn : N.Bounds n) (h : μ.ker ≤ N.action.left.ker)
    (l : List N.G) (hl : listGroup l = μ.ker) (ls : l.length ≤ Fintype.card P ^ 2)
    (A : PrincipalAt N μ n r wp cp)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) (y : N.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((directWork wp wt).eval (workScale d) n) ((combinedCalls cp ct).eval (Scales.mk d).P n) :=
  solve hd hn h l hl ls (directScreens hd main A T) y

end GI.Vector.Homogeneous.Terminal.Descent.Enumeration
