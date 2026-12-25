module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Split
public import GIReduce.Bound.Enumeration.Ordinary.Prepared

@[expose] public section

/-!
# Ordinary-frame invariant for the homogeneous vector service

The choice of split is irrelevant. Each split port has an auxiliary
destination, and the terminal algorithm issues only short requests.
The local charge for selecting the branch introduces no visit.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}}

theorem splitCase_clear (inc : (vectors R t e).Inclusion X)
    (aux : (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e).Inclusion X)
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
    Mixed.Clear X z ((splitCase inc aux models est price N A hn hr path localMass z go hl hm y
      finish sound T).visits f) := by
  let i : Fin T.b := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) T.many⟩
  have many : 2 ≤ Fintype.card (Fin T.b) := by rw [Fintype.card_fin]; exact T.many
  apply split_clear inc aux models est N A hn hr path localMass z go hl hm y finish sound T.system
    many T.primitive i (A.wide_edge T i models est (Mixed.factor_pos d e))
    (probeFragment inc models est price A T.system hn path localMass z go hl many i)
    (localWork t.other j) (localCalls t.other j) f
  intro w hw
  change w ∈ [_] at hw
  rw [List.mem_singleton] at hw
  subst w
  exact True.intro

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} {hd : 5 ≤ d}

variable (S : Core t hd k) (price : Mixed.Budget t e) (grants : Reserve.Grants t find q j)
    (search : Search R t e find) (terminal : Terminal R t e)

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

theorem homogeneous_clear :
    Mixed.Clear (family R t e hd k) z
      ((homogeneous S price grants search terminal N A hn hr path localMass z go hl hm
        y finish sound).visits f) := by
  dsimp only [homogeneous,service,charged]
  split
  · exact Mixed.clear_nil
  · rename_i b _
    exact splitCase_clear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.branch f

end GI.Faithful.Ordinary.Frame.Enumeration.Prepared
