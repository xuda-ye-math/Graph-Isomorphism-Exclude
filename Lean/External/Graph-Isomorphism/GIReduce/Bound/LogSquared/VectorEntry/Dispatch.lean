module

public import GIReduce.Bound.LogSquared.Stages.Cover
public import GIReduce.Vector.Homogeneous.Quartic.System.Relative
public import GIReduce.Bound.LogSquared.VectorEntry.Terminal

@[expose] public section

/-!
# One partition charge followed by exactly one homogeneous branch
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

abbrev SplitCase(R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{i})
    (c : Rules) (l t work calls : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (size j e) → GI.Vector.Source.Sourced N.action (size j e) →
    A.roots.length ≤ (size j e)^12 →
    Track.Reaches R e A.profile → A.profile.mass ≤ 2 * R.maxLog →
    ∀ (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z),
      (Track.family R e X).label z = A.profile.label →
      (Track.family R e X).mass z = A.profile.mass →
      ∀ (y : N.VectorPair) (finish : N.Raw → (Track.family R e X).Reply z),
        (∀ a, y.Good a → (Track.family R e X).Good z (finish a)) →
        Split.Branch A.linear A.top.ker → Wide.Action go work calls

/-- Choose the restriction and retain the actual preimage on a cyclic exit.
The caller must account for producing these data within its local fee. -/
structure Decision (A : Relative N u w v) (budget : ℕ) where
  test : A.PreparedTest
  cost : ℕ
  priced : cost ≤ budget

abbrev Search (R : Frame j) (e budget : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (size j e) → A.roots.length ≤ (size j e)^12 →
    Track.Reaches R e A.profile → Decision A budget

def dispatch (fee : ℕ) (select : Search R e fee) (stop : TerminalService R e c l t work calls)
    (split : SplitCase R e X c l t work calls) :
    Service R e X c l t (fee + (size j e)^96 + work) calls :=
  fun N A hn src hr path localMass z go hl hm y finish sound =>
    let D := select N A hn hr path
    let next : Wide.Action go work calls :=
      match D.test with
      | .inl a => (stop N A a.1 a.2 hn src hr path y).action z go finish sound
      | .inr B => split N A hn src hr path localMass z go hl hm y finish sound B.branch
    (Stages.charge go work calls (D.cost + A.testPrice (A.plainTest D.test)) next).widen go
      (Nat.add_le_add_right (Nat.add_le_add D.priced (A.test_price _ hn)) _) le_rfl

end GI.LogSquared.Wide.VectorEntry
end
