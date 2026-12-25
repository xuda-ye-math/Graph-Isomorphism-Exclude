module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Prepared
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Actions
public import GIReduce.Vector.Homogeneous.Quartic.Split.Wide

@[expose] public section

/-!
# Children of a prepared homogeneous transport

The initial comparison, the regular probe and recursive block pairs
all use these addresses. A terminal group issues short requests only.
A split has at most one child per ordered block pair, one probe and
one attachment. The bound applies even on invalid replies.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} {hd : 5 ≤ d}

abbrev family (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  extended R t e hd k (fullAttachments R t e)

variable (S : Core t hd k) (price : Mixed.Budget t e) (grants : Reserve.Grants t find q j)
    (search : Search R t e find) (terminal : Terminal R t e)

def homogeneous : VectorService R t e (family R t e hd k) :=
  service hd price grants search terminal
    (splitCase (vectorInclusion R t e hd k (fullAttachments R t e))
      (extraInclusion R t e hd k (fullAttachments R t e)) S.models S.estimates price)

variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile) (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e (family R t e hd k)).Node)
    (go : Mixed.Respond R t e (family R t e hd k) z)
    (hl : (Mixed.family R e (family R t e hd k)).label z = A.profile.label)
    (hm : (Mixed.family R e (family R t e hd k)).mass z = A.profile.mass)
    (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e (family R t e hd k)).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e (family R t e hd k)).Good z (finish a))
    (f : R.ShortAnswers t.rules)

omit [DecidableEq P] in
private theorem blocks (T : Split.Branch A.linear A.top.ker) : T.b ≤ u := by
  let i : Fin T.b := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) T.many⟩
  have h := (Nat.le_mul_of_pos_right _ (A.degree_positive T.system i)).trans_eq
    (A.degree_partition T.system i)
  rwa [Fintype.card_fin] at h

theorem children :
    let D := homogeneous S price grants search terminal N A hn hr path localMass z go hl hm
      y finish sound
    (D.visits f).length ≤ u^2 + 2 := by
  dsimp only [homogeneous,service,charged]
  split
  · exact Nat.zero_le _
  · rename_i b _
    apply le_trans (splitCase_visits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.branch f)
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (blocks N A b.branch) 2) _

theorem payment :
    let c := search N A hn hr path
    let D := homogeneous S price grants search terminal N A hn hr path localMass z go hl hm
      y finish sound
    c.cost + A.testPrice (A.plainTest c.test) ≤ D.body.localCost f := by
  dsimp only [homogeneous,service,charged,Query.localCost,Restriction.decide]
  exact Nat.le_add_right _ _

end GI.Faithful.Ordinary.Frame.Quartic.Prepared
