module

public import GIReduce.Bound.Enumeration.Ordinary.Projected
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Reentry
public import GIReduce.Vector.Homogeneous.Quartic.Split.Wide

@[expose] public section

/-!
# Children of a vector split

Each nontrivial cell and the optional probe use a vector port.
The last query uses an attachment port. All three ports enter the
auxiliary summand, so they require no ordinary lift certificate.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

open GI.Faithful.Ordinary.Frame.Quartic (cellFragment fullAttachPort fullAttachKind)

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]

namespace Script

open GI.Faithful.Ordinary.Frame.Quartic.Script (Good gated series)

variable (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)
    (y : N.VectorPair) {z : (Mixed.family R e X).Node} (go : Mixed.Respond R t e X z)
    (row : ∀ a b, Branch.Fragment go N.Clipped (Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0)
    (last : ∀ r h, (Mixed.family R e X).Port z N.Raw
      (gated A S base y r (.inr h)) (A.attachmentFull S base).mass)


theorem assemble_clear
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (many : 2 ≤ Fintype.card I) (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (hk : ∀ r h, ((Mixed.family R e X).label ((Mixed.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee calls : ℕ) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (f : R.ShortAnswers t.rules) (hp : Mixed.Clear X z (probe.visits f))
    (h : ∀ a b, Mixed.Clear X z ((row a b).visits f))
    (hs : ∀ r a, Mixed.Clear X z [(last r a).child]) :
    Mixed.Clear X z ((Quartic.Script.assemble A S base y go row last probe many hl hm hk fee calls finish sound).visits f) := by
  let T := series A S base y go row last (probe.body.run f)
  change Mixed.Clear X z (probe.visits f ++ (T.trace (Quartic.Script.program fee A S base) f).flatMap
    (fun q => (T.part q).visits f))
  apply hp.append
  apply Mixed.clear_flatMap
  rintro (⟨a,b⟩ | c) _
  · exact h a b
  · exact hs _ c

end Script

theorem cell_clear (inc : (vectors R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (hn : N.Bounds (vectorSize t j)) (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (y : N.VectorPair) (many : 2 ≤ Fintype.card I) (a b : I) (f : R.ShortAnswers t.rules) :
    Mixed.Clear X z ((cellFragment inc models est A S hn path localMass z go hl y many a b).visits f) := by
  dsimp only [cellFragment]
  split
  · exact Mixed.clear_nil
  · intro w hw
    change w ∈ [_] at hw
    rw [List.mem_singleton] at hw
    subst w
    exact True.intro

theorem split_clear (inc : (vectors R t e).Inclusion X)
    (aux : (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (S : Split.System A.linear A.top.ker I)
    (many : 2 ≤ Fintype.card I) (primitive : S.τ.Primitive) (base : I)
    (edge : Mixed.Edge d (Mixed.factor d e) A.profile (A.attachmentFull S base))
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (fee calls : ℕ) (f : R.ShortAnswers t.rules)
    (hp : Mixed.Clear X z (probe.visits f)) :
    Mixed.Clear X z ((splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound S
      many primitive base edge probe fee calls).visits f) := by
  let child : Child R t e := ⟨p,P,u,w,v,N,A,hn,hr,path,localMass,y⟩
  let task (r : A.Relations S base) (a : I → I → N.Clipped) : GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment R t e :=
    ⟨child,I,many,S,primitive,base,path.extend edge,a,r.generators,r.short⟩
  have hs (r : A.Relations S base) (a : I → I → N.Clipped) :
      Label.Step (task r a).profile.label ((Mixed.family R e X).label z) := by
    rw [hl]
    exact edge.step
  exact Script.assemble_clear A S base y go (cellFragment inc models est A S hn path localMass z go hl y many)
    (fun r a => fullAttachPort aux z (task r a) (hs r a)) probe many hl hm
    (fun r a => fullAttachKind aux z (task r a) (hs r a)) fee calls finish sound f hp
    (fun a b => cell_clear inc models est A S hn path localMass z go hl y many a b f) (by
      intro r a w hw
      rw [List.mem_singleton] at hw
      subst w
      exact True.intro)

end GI.Faithful.Ordinary.Frame.Enumeration
