module

public import GIReduce.Bound.LogSquared.VectorEntry.Attachment
public import GIReduce.Bound.LogSquared.VectorEntry.Probe
public import GIReduce.Bound.LogSquared.VectorEntry.Bind

@[expose] public section

/-!
# Bounding the actual ordered trace by two fourth powers
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable {I : Type} [Fintype I] [DecidableEq I]
open GI.Faithful.Ordinary.Frame.Quartic
namespace Ordered
open Script
variable (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)
    (y : N.VectorPair) {z : (Track.family R e X).Node} (go : Track.Respond R e X c l t z)
    (row : ∀ a b, Wide.Fragment go N.Clipped (Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0)

def gated (r : A.Relations S base) : ∀ q, Output N I q → Prop
  | .inl i, a => Good A S y (.inl i) a
  | .inr h, a => A.ExactCells S y h ∧ Relative.Relations.Good A S base r → y.Good a

variable (last : ∀ r h, (Track.family R e X).Port z N.Raw
    (gated A S base y r (.inr h)) (A.attachmentFull S base).mass)
    (r : A.Relations S base)

def weight : Ask N I → ℕ
  | .inl (a,_) => (A.child S a).profile.mass
  | .inr _ => (A.attachmentFull S base).mass

def series : Batch go (Output N I) where
  good := gated A S base y r
  mass := weight A S base
  piece
    | .inl (a,b) => row a b
    | .inr h => Wide.direct go (last r h) True 0 0 0


theorem balanced
    (many : 2 ≤ Fintype.card I) (hm : (Track.family R e X).mass z = A.profile.mass)
    (hk : ∀ h, ((Track.family R e X).label ((Track.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee : ℕ) (f : Inputs R c l t) :
    (((series A S base y go row last r).visits (program fee A S base) f).map
      (fun q => (Track.family R e X).weight ((Track.family R e X).next z q))).sum ≤
      2 * (Track.family R e X).mass z ^ 4 := by
  let D := series A S base y go row last r
  rw [Batch.visits,Batch.trace,Script.trace,List.flatMap_append,List.map_append,List.sum_append,
    two_mul]
  refine add_le_add ((row_weight D f Sum.inl (pairs A S base)).trans ?_) ?_
  · apply Branch.fourth_split _ (fun i => (D.mass (.inl i):ℝ)) many (pairs_length A S base).le
    rintro ⟨a,b⟩ _
    refine ⟨Nat.cast_nonneg _,?_⟩
    change (Fintype.card I : ℝ) * (A.child S a).profile.mass ≤ _
    rw [hm,← Nat.cast_mul,A.child_mass]
  · let a := (collect N (pairs A S base)).run (D.answer f)
    let B := Track.family R e X
    change ([B.weight (B.next z (last r a).child)] : List ℝ).sum ≤ B.mass z ^ 4
    rw [List.sum_singleton,Branch.weight,hk,ite_eq_right (by decide)]
    have h := (last r a).small.trans_eq (congrArg (Nat.cast : ℕ → ℝ) (A.attachmentFull_mass S base))
    exact pow_le_pow_left₀ (zero_le_one.trans (B.positive _)) (h.trans_eq hm.symm) _

def assemble
    (probe : Wide.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (many : 2 ≤ Fintype.card I) (hl : (Track.family R e X).label z = A.profile.label)
    (hm : (Track.family R e X).mass z = A.profile.mass)
    (hk : ∀ r h, ((Track.family R e X).label ((Track.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee : ℕ) (finish : N.Raw → (Track.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Track.family R e X).Good z (finish a)) :
    Wide.Action go fee 0 := by
  let T := series A S base y go row last
  refine afterProbe probe T (program fee A S base) finish ?_ ?_ ?_
    (fun a f => (Script.cost _ _ _ _ _).le)
    (fun a => balanced A S base y go row last a many hm (hk a) fee)
  · rw [hl]
    rfl
  · rw [hm]
    exact_mod_cast (Nat.mul_le_mul_right (A.child S base).profile.mass many).trans_eq
      (A.child_mass S base)
  · intro a f h₀ h
    apply sound
    apply Script.valid ((T a).answer f) fee A S base y
    rintro (i | h') hi
    · exact h _ hi
    · exact fun hc => h _ hi ⟨hc,h₀⟩

end Ordered

end GI.LogSquared.Wide.VectorEntry
end
