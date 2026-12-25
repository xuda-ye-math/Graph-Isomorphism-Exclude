module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Selection
public import GIReduce.Vector.Homogeneous.Quartic.System.Local

@[expose] public section

/-!
# A vector decision retaining the cyclic preimage

When the two normal restrictions are homogeneous the same search
produces a short generating list of the cyclic preimage. Passing
that list to the terminal service avoids an independent kernel
computation. The nonhomogeneous case uses the ordinary split action.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {find : Monomial} {q : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure Choice (A : Relative N u w v) (limit : ℕ) where
  test : A.PreparedTest
  cost : ℕ
  priced : cost ≤ limit

abbrev Search (R : Frame j) (t : Raised.Plan) (e : ℕ) (find : Monomial) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile →
      Choice A (find.eval (GI.Quartic.workScale d) (vectorSize t j))

abbrev Terminal (R : Frame j) (t : Raised.Plan) (e : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (C : Split.Cyclic A.top.ker d u), A.LiftList C →
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile → ∀ y : N.VectorPair, TerminalAnswer R t N y

def service (hd : 5 ≤ d) (price : Mixed.Budget t e)
    (grants : Reserve.Grants t find q j) (search : Search R t e find)
    (terminal : Terminal R t e) (branch : SplitCase R t e X) :
    VectorService R t e X :=
  fun N A hn hr path localMass z go hl hm y finish sound =>
    let c := search N A hn hr path
    let h := Restriction.decide hd grants A hn ⟨A.plainTest c.test,c.cost,c.priced⟩
    charged hd price go h.cost h.priced <|
      match c.test with
      | .inl a => (terminal N A a.1 a.2 hn hr path y).action z go finish sound
      | .inr b => branch N A hn hr path localMass z go hl hm y finish sound b.branch

end GI.Faithful.Ordinary.Frame.Quartic.Prepared
