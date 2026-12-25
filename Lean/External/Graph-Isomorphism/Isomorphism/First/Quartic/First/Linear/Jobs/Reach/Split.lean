module

public import GIReduce.Bound.Enumeration.Ordinary.Projected
public import GIReduce.Bound.Enumeration.Ordinary.Source.Entries
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Series
public import GIReduce.Vector.Homogeneous.Quartic.Split.Wide

@[expose] public section

/-!
# Admissible destinations of the concrete split

The solver may visit any number of its vector cells. Each one
inherits the point order and permutation source of its parent. Only the last
port can point to an attachment. The guard proved on the concrete
table discharges exactly the premise of the attachment predicate.
-/


noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

open GI.Faithful.Ordinary.Frame.Quartic (cellFragment fullAttachPort fullAttachKind)

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]

theorem cell_meets (inc : (vectors R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (hn : N.Bounds (vectorSize t j)) (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (y : N.VectorPair) (many : 2 ≤ Fintype.card I) (a b : I) (f : R.ShortAnswers t.rules)
    (ok : X.Job → Prop)
    (hvec : ∀ x : Child R t e, (N.points.Nodup → x.frame.points.Nodup) →
      (GI.Vector.Source.Sourced N.action (vectorSize t j) →
        GI.Vector.Source.Sourced x.frame.action (vectorSize t j)) → ok (inc.place x)) :
    Mixed.Meets X z ok ((cellFragment inc models est A S hn path localMass z go hl y many a b).visits f) := by
  dsimp only [cellFragment]
  split
  · exact Mixed.meets_nil
  · intro w hw
    change w ∈ [_] at hw
    rw [List.mem_singleton] at hw
    subst w
    exact hvec _ (fun h => h) (A.block_sourced S a)

theorem split_meets (inc : (vectors R t e).Inclusion X)
    (aux : (fullAttachments R t e).Inclusion X)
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
    (hf : ∀ x : R.Request t.rules, x.val.Good (f x))
    (hg : ∀ w, (Mixed.family R e X).Good ((Mixed.family R e X).next z w) ((go w).run f))
    (ok : X.Job → Prop)
    (hvec : ∀ x : Child R t e, (N.points.Nodup → x.frame.points.Nodup) →
      (GI.Vector.Source.Sourced N.action (vectorSize t j) →
        GI.Vector.Source.Sourced x.frame.action (vectorSize t j)) → ok (inc.place x))
    (hat : ∀ a : FullAttachment R t e, a.gate → ok (aux.place a))
    (hp : Mixed.Meets X z ok (probe.visits f)) :
    Mixed.Meets X z ok ((splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound S
      many primitive base edge probe fee calls).visits f) := by
  let child : Child R t e := ⟨p,P,u,w,v,N,A,hn,hr,path,localMass,y⟩
  let task (r : A.Relations S base) (a : I → I → N.Clipped) : FullAttachment R t e :=
    ⟨child,I,many,S,primitive,base,path.extend edge,a,r.generators,r.short⟩
  have hs (r : A.Relations S base) (a : I → I → N.Clipped) :
      Label.Step (task r a).profile.label ((Mixed.family R e X).label z) := by
    rw [hl]
    exact edge.step
  exact Script.assemble_meets A S base y go (cellFragment inc models est A S hn path localMass z go hl y many)
    (fun r a => fullAttachPort aux z (task r a) (hs r a)) probe many hl hm
    (fun r a => fullAttachKind aux z (task r a) (hs r a)) fee calls finish sound f hf hg ok hp
    (fun a b => cell_meets inc models est A S hn path localMass z go hl y many a b f ok hvec) (by
      intro r a hc hr w hw
      rw [List.mem_singleton] at hw
      subst w
      exact hat (task r a) ⟨hc,hr⟩)

end GI.Faithful.Ordinary.Frame.Enumeration
