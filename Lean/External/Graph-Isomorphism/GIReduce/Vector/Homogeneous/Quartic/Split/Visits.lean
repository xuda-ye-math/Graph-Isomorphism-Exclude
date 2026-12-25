module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Action

@[expose] public section

/-!
# Counting the actual recursive visits

The transcript contains all ordered pairs, but zero vectors may
remove child calls. In addition to the probe, at most one preliminary
address and one vector address per ordered pair are visited.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]

namespace Script

private theorem length_flat {α β : Type*} (g : α → List β) (h : ∀ a, (g a).length ≤ 1)
    (l : List α) : (l.flatMap g).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a s ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    exact (Nat.add_le_add (h a) ih).trans_eq (Nat.add_comm _ _)

variable (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)
    (y : N.VectorPair) {z : (Mixed.family R e X).Node} (go : Mixed.Respond R t e X z)
    (row : ∀ a b, Branch.Fragment go N.Clipped (Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0)
    (last : ∀ r h, (Mixed.family R e X).Port z N.Raw
      (gated A S base y r (.inr h)) (A.attachmentFull S base).mass)

theorem series_visits (r : A.Relations S base) (fee : ℕ) (f : R.ShortAnswers t.rules)
    (h : ∀ a b, ((row a b).visits f).length ≤ 1) :
    ((series A S base y go row last r).visits (program fee A S base) f).length ≤
      Fintype.card I ^ 2 + 1 := by
  let T := series A S base y go row last r
  have hs : ∀ q, ((T.part q).visits f).length ≤ 1 := by
    rintro (⟨a,b⟩ | c)
    · exact h a b
    exact le_rfl
  refine (length_flat (fun q => (T.part q).visits f) hs (T.trace (program fee A S base) f)).trans_eq ?_
  rw [Branch.Series.trace,trace,List.length_append,List.length_map,pairs_length]
  rfl

theorem assemble_visits
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (many : 2 ≤ Fintype.card I) (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (hk : ∀ r h, ((Mixed.family R e X).label ((Mixed.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee calls : ℕ) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (f : R.ShortAnswers t.rules) (h : ∀ a b, ((row a b).visits f).length ≤ 1) :
    ((assemble A S base y go row last probe many hl hm hk fee calls finish sound).visits f).length ≤
      (probe.visits f).length + (Fintype.card I ^ 2 + 1) := by
  change (probe.visits f ++ (series A S base y go row last (probe.body.run f)).visits
    (program fee A S base) f).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_left (series_visits A S base y go row last _ fee f h) _

end Script

theorem cell_visits (inc : (vectors R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (hn : N.Bounds (vectorSize t j)) (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (y : N.VectorPair) (many : 2 ≤ Fintype.card I) (a b : I) (f : R.ShortAnswers t.rules) :
    ((cellFragment inc models est A S hn path localMass z go hl y many a b).visits f).length ≤ 1 := by
  dsimp only [cellFragment]
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem split_visits (inc : (vectors R t e).Inclusion X)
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
    (fee calls : ℕ) (f : R.ShortAnswers t.rules) :
    ((splitAction inc aux models est N A hn hr path localMass z go hl hm y finish sound S
      many primitive base edge probe fee calls).visits f).length ≤
      (probe.visits f).length + (Fintype.card I ^ 2 + 1) := by
  let child : Child R t e := ⟨p,P,u,w,v,N,A,hn,hr,path,localMass,y⟩
  let task (r : A.Relations S base) (a : I → I → N.Clipped) : FullAttachment R t e :=
    ⟨child,I,many,S,primitive,base,path.extend edge,a,r.generators,r.short⟩
  have hs (r : A.Relations S base) (a : I → I → N.Clipped) :
      Label.Step (task r a).profile.label ((Mixed.family R e X).label z) := by
    rw [hl]
    exact edge.step
  exact Script.assemble_visits A S base y go (cellFragment inc models est A S hn path localMass z go hl y many)
    (fun r a => fullAttachPort aux z (task r a) (hs r a)) probe many hl hm
    (fun r a => fullAttachKind aux z (task r a) (hs r a)) fee calls finish sound f
    (fun a b => cell_visits inc models est A S hn path localMass z go hl y many a b f)

end GI.Faithful.Ordinary.Frame.Quartic
