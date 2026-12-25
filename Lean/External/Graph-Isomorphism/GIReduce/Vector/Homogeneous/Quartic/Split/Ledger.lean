module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Script
public import GIReduce.Vector.Homogeneous.Quartic.Split.Enlarged
public import GIReduce.Vector.Homogeneous.Quartic.Split.Probed

@[expose] public section

/-!
# From typed split requests to the fourth-power ledger

Only a nonzero pair needs a child visit, while the table question
always visits a preliminary child. The bound counts all ordered pairs,
so no assertion about the replies is needed for this estimate.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]

namespace Script

variable (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)
    (y : N.VectorPair) {z : (Mixed.family R e X).Node} (go : Mixed.Respond R t e X z)
    (row : ∀ a b, Branch.Fragment go N.Clipped (Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0)

def gated (r : A.Relations S base) : ∀ q, Output N I q → Prop
  | .inl i, a => Good A S y (.inl i) a
  | .inr h, a => A.ExactCells S y h ∧ Relative.Relations.Good A S base r → y.Good a

variable (last : ∀ r h, (Mixed.family R e X).Port z N.Raw
    (gated A S base y r (.inr h)) (A.attachmentFull S base).mass)
    (r : A.Relations S base)

def weight : Ask N I → ℕ
  | .inl (a,_) => (A.child S a).profile.mass
  | .inr _ => (A.attachmentFull S base).mass

def series : Branch.Series go (Output N I) where
  good := gated A S base y r
  guard _ := True
  mass := weight A S base
  work _ := 0
  calls _ := 0
  part
    | .inl (a,b) => row a b
    | .inr h => (last r h).fragment go True 0 0 0

theorem balanced
    (many : 2 ≤ Fintype.card I) (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (hk : ∀ h, ((Mixed.family R e X).label ((Mixed.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee : ℕ) (f : R.ShortAnswers t.rules) :
    (series A S base y go row last r).SplitLedger f tag
      ((series A S base y go row last r).trace (program fee A S base) f) (Fintype.card I) := by
  have hc := counts ((series A S base y go row last r).answer f) fee A S base
  refine ⟨many,?_,?_,hc.1.le,?_,hc.2.le,?_⟩
  · rintro (i | a) _ h <;> cases h
  · rintro (i | a) _ h
    · cases h
    intro q hq
    change q ∈ [(last r a).child] at hq
    rw [List.mem_singleton] at hq
    exact hq.symm ▸ hk a
  · rintro (i | a) _ h
    · cases h
    change ((A.attachmentFull S base).mass : ℝ) ≤ _
    rw [hm,A.attachmentFull_mass S base]
  · rintro (⟨a,b⟩ | c) _ h
    · change (Fintype.card I : ℝ) * (A.child S a).profile.mass ≤ _
      rw [hm,← Nat.cast_mul,A.child_mass]
    cases h

theorem sum_zero {α : Type} (l : List α) :
    (l.map (fun _ => (0:ℕ))).sum = 0 := by
  induction l <;> simp_all

def assemble
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (many : 2 ≤ Fintype.card I) (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (hk : ∀ r h, ((Mixed.family R e X).label ((Mixed.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee calls : ℕ) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a)) :
    Branch.Action go fee calls := by
  let T := series A S base y go row last
  refine Branch.Series.probedSplitAction probe T (program fee A S base) tag finish ?_ ?_
    (fun _ _ _ _ => True.intro) ?_ ?_ ?_
    (fun a => balanced A S base y go row last a many hm (hk a) fee)
  · rw [hl]
    rfl
  · rw [hm]
    exact_mod_cast (Nat.mul_le_mul_right (A.child S base).profile.mass many).trans_eq
      (A.child_mass S base)
  · intro a f h₀ h
    apply sound
    apply valid ((T a).answer f) fee A S base y
    rintro (i | c) hi
    · exact h _ hi
    · exact fun hc => h _ hi ⟨hc,h₀⟩
  · intro a f
    rw [cost]
    change fee + (List.map (fun _ => (0:ℕ)) _).sum ≤ fee
    rw [sum_zero,add_zero]
  · intro a f
    change (List.map (fun _ => (0:ℕ)) _).sum ≤ calls
    rw [sum_zero]
    exact Nat.zero_le _

end Script

end GI.Faithful.Ordinary.Frame.Quartic
