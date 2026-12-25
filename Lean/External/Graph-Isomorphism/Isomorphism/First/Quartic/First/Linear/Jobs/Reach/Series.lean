module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Meet
public import GIReduce.Vector.Homogeneous.Quartic.Split.Reach

@[expose] public section

/-!
# A split only reaches attachments with the right table and relations

The ordered cell requests are followed by a single attachment. Its
data are those collected from the actual replies, so correctness of
the probe and cell answers proves the gate before the attachment
itself is run. Its own answer is never used to establish the gate.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]

namespace Script

open GI.Faithful.Ordinary.Frame.Quartic.Script

variable (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)
    (y : N.VectorPair) {z : (Mixed.family R e X).Node} (go : Mixed.Respond R t e X z)
    (row : ∀ a b, Branch.Fragment go N.Clipped (Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0)
    (last : ∀ r h, (Mixed.family R e X).Port z N.Raw
      (gated A S base y r (.inr h)) (A.attachmentFull S base).mass)

theorem assemble_meets
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (many : 2 ≤ Fintype.card I) (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (hk : ∀ r h, ((Mixed.family R e X).label ((Mixed.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee calls : ℕ) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (f : R.ShortAnswers t.rules)
    (hf : ∀ x : R.Request t.rules, x.val.Good (f x))
    (hg : ∀ w, (Mixed.family R e X).Good ((Mixed.family R e X).next z w) ((go w).run f))
    (ok : X.Job → Prop) (hp : Mixed.Meets X z ok (probe.visits f))
    (ho : ∀ i k, Mixed.Meets X z ok ((row i k).visits f))
    (hlast : ∀ r a, A.ExactCells S y a → Relative.Relations.Good A S base r →
      Mixed.Meets X z ok [(last r a).child]) :
    Mixed.Meets X z ok ((Quartic.Script.assemble A S base y go row last probe many hl hm hk fee calls finish sound).visits f) := by
  obtain ⟨hc,hr,_⟩ := assemble_delivers A S base y go row last probe many hl hm hk fee calls
    finish sound f (fun x _ => hf x) (fun w _ _ => hg w)
  let r := probe.body.run f
  let T := series A S base y go row last r
  let p := Quartic.Script.program fee A S base
  let cells := (collect N (Quartic.Script.pairs A S base)).run (T.answer f)
  have he : T.trace p f = (Quartic.Script.pairs A S base).map Sum.inl ++ [.inr cells] := Quartic.Script.trace _ _ _ _ _
  change Mixed.Meets X z ok (probe.visits f ++ T.visits p f)
  apply hp.append
  intro w hw
  obtain ⟨s,hs,hws⟩ := List.mem_flatMap.mp hw
  rw [he,List.mem_append] at hs
  rcases hs with hs|hs
  · obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp hs
    exact ho i k w hws
  · obtain rfl := List.mem_singleton.mp hs
    exact hlast r cells hc hr w hws

end Script

end GI.Faithful.Ordinary.Frame.Enumeration
