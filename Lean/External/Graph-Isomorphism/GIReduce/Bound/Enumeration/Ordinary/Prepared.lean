module

public import GIReduce.Bound.Enumeration.Ordinary.TerminalTable
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Homogeneous

@[expose] public section

/-!
# Prepared homogeneous transport with recursive block tests
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Tasks GI.Vector.Homogeneous

export GI.Faithful.Ordinary.Frame.Quartic (fullAttachments splitAction probeFragment probe_visits split_visits)

universe i

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}}

def splitCase (inc : (vectors R t e).Inclusion X)
    (aux : (fullAttachments R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget t e) :
    SplitCase R t e X :=
  fun N A hn hr path localMass z go hl hm y finish sound T =>
    let i : Fin T.b := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) T.many⟩
    have many : 2 ≤ Fintype.card (Fin T.b) := by rw [Fintype.card_fin]; exact T.many
    splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound T.system
      many T.primitive i
      (A.wide_edge T i models est (Mixed.factor_pos d e))
      (probeFragment inc models est price A T.system hn path localMass z go hl many i)
      (localWork t.other j) (localCalls t.other j)

theorem splitCase_visits (inc : (vectors R t e).Inclusion X)
    (aux : (fullAttachments R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget t e)
    {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (T : Split.Branch A.linear A.top.ker) (f : R.ShortAnswers t.rules) :
    ((splitCase inc aux models est price N A hn hr path localMass z go hl hm y finish sound T).visits f).length ≤
      T.b ^ 2 + 2 := by
  let i : Fin T.b := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) T.many⟩
  have many : 2 ≤ Fintype.card (Fin T.b) := by rw [Fintype.card_fin]; exact T.many
  have hp := probe_visits inc models est price A T.system hn path localMass z go hl many i f
  refine (split_visits inc aux models est N A hn hr path localMass z go hl hm y finish sound T.system
    many T.primitive i (A.wide_edge T i models est (Mixed.factor_pos d e))
    (probeFragment inc models est price A T.system hn path localMass z go hl many i)
    (localWork t.other j) (localCalls t.other j) f).trans ?_
  refine (Nat.add_le_add_right hp _).trans ?_
  rw [Fintype.card_fin]
  omega

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration.Prepared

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

end GI.Faithful.Ordinary.Frame.Enumeration.Prepared
