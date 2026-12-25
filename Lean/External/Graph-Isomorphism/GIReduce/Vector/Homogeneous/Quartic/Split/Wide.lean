module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Price
public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Fragment
public import GIReduce.Vector.Homogeneous.Quartic.Split.Visits
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Decision

@[expose] public section

/-!
# Closing the split case with a primitive block system

The quartic top allowance is derived from primitivity of the denoted
action. The caller supplies inclusions of the vector and preliminary
addresses, with no extra order certificate.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

open GI.Faithful.Ordinary.Frame.Mixed

theorem wide_edge (T : Branch A.linear A.top.ker) (i : Fin T.b)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {e : ℕ} (he : 0 < e) :
    Edge d e A.profile (A.attachmentFull T.system i) := by
  exact Vector.attachment_wide (A.fullFactors T.system i) models est
    (fun _ => T.system.kernel_section A.topProjection i) he (Fact.out : p.Prime).one_lt A.positive
    (A.degree_positive T.system i) (A.degree_partition T.system i).le
    (le_refl _) (A.joint_allowance T)

end GI.Vector.Homogeneous.Relative

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Tasks GI.Vector.Homogeneous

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

end GI.Faithful.Ordinary.Frame.Quartic
