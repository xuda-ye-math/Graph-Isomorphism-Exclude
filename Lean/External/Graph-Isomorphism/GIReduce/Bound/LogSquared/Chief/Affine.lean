module

public import GIReduce.Bound.LogSquared.Chief.Perfect
public import GIReduce.Bound.LogSquared.Chief.Source

@[expose] public section

/-!
# Elementary layers over a single position

The paired cover is retained by the affine job. Its cost is measured
at the original small-index size. No traversal of a vector space or
enumeration of the subgroup of pairs is charged as a cheap operation.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Faithful.Inflated GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

/-- The source is a proof of a promise, not a separate machine input. -/
def FromCover {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (F : Frame.{0,0,0} p P d) (size : ℕ) : Prop :=
  ∃ n ≤ size, ∃ H : Subgroup (Perm n), Nonempty (Vector.Source.Origin H F.action)

structure Transport (d k : ℕ) where
  run (size : ℕ) {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {F : Frame.{0,0,0} p P d} (x : Job F) : AffineInput F k size → FromCover F size →
      x.Reply × ℕ

def Tariff (A : Transport d k) (a b : ℕ) : Prop :=
  ∀ (size : ℕ) {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {F : Frame.{0,0,0} p P d} (x : Job F) (h : AffineInput F k size) (hs : FromCover F size),
    (A.run size x h hs).2 ≤ LogSquaredBudget a b size d

variable (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (hb : t.J.cover.denominator ≤ B.group) [v : B.VectorLayer U]

def leaves (A : Transport d k) (hp : Tariff A a b) :
    AtOne (t.quotient B) (B.passage U v.strict.le) (LogSquaredBudget a b N d) :=
  fun _ a e hl =>
    let _ := ChiefStep.section_normal (B := B.group) (U := U.group)
    let hg : GammaHat d B.cover.denote := (B.enlarge hb).classBound
    let x := Site.boundedJob t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U)
    let hf : AffineInput (Site.boundedFrame t.pairDomain e (B.factor U) hg (B.chart U)) k N := by
      have hn : t.affineInput ≤ N^6 := Nat.pow_le_pow_left h.1 _
      refine ⟨t.min_measure.trans h.1,B.characteristic_parameter U hb,?_,?_,?_,?_,?_⟩
      · exact Slice.section_order t B U hb h he
      · rw [pair_card]
        exact t.affineInput_card.trans hn
      · have hs := B.chart_size U
        exact (max_le (hs.1.trans t.affineInput_square) (hs.2.trans t.affineInput_square)).trans hn
      · rw [Site.bounded_points]
        exact t.affineInput_card.trans hn
      · rw [Site.bounded_gens]
        exact (short_pair t.pairDomain hl).trans (t.affineInput_pair.trans hn)
    have hs : FromCover (Site.boundedFrame t.pairDomain e (B.factor U) hg (B.chart U)) N := by
      have hd := t.degree_le.trans h.1
      exact ⟨t.J.degree,by omega,t.J.cover.group,⟨origin B.cover.project
        B.cover.project_surjective (B.factor U) e.left (B.characteristic U)⟩⟩
    let r := A.run N x hf hs
    ⟨⟨Site.shift t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U) r.1,1⟩,
      Site.shift_exact t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U) r.1,
      le_rfl,fun _ => r.2,by
        change r.2 ≤ 1 * _
        rw [one_mul]
        exact hp N x hf hs⟩

omit v in
theorem single_cost {rate : ℕ} (hu : B.group ≤ U.group) (z : t.AtSlice U)
    (leaf : AtOne (t.quotient B) (B.passage U hu) rate)
    (hq : t.q = 1) (hr : rate ≤ LogSquaredBudget a b N d) :
    (Inflated.linear hu z leaf).data.visits ≤ z.data.visits +
      LogSquaredBudget a (64 + (1+b+1)) N d := by
  have hc := linear_visits hu z leaf
  rw [hq] at hc
  have hs := product (LogSquaredBudget.constant 64 N d)
    (sum (LogSquaredBudget.constant 1 N d) hr)
  rw [Nat.zero_add,Nat.zero_add] at hs
  exact hc.trans (Nat.add_le_add_left hs _)

end GI.LogSquared.Chief
