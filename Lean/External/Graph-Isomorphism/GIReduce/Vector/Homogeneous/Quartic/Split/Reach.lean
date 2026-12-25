module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Action

@[expose] public section

/-!
# Valid transcripts reach a genuine preliminary address

The final address can be totalized on malformed input. On a valid
probe and valid comparisons the concrete table and denominator already
satisfy its semantic gate before its own answer is used.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]

namespace Script

variable (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)
    (y : N.VectorPair) {z : (Mixed.family R e X).Node} (go : Mixed.Respond R t e X z)
    (row : ∀ a b, Branch.Fragment go N.Clipped (Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0)
    (last : ∀ r h, (Mixed.family R e X).Port z N.Raw
      (gated A S base y r (.inr h)) (A.attachmentFull S base).mass)

/-- The table depends only on the row runs, even for incorrect replies. -/
theorem collected (r : A.Relations S base) (f : R.ShortAnswers t.rules) :
    (collect N (pairs A S base)).run ((series A S base y go row last r).answer f) =
      fun a b => (row a b).body.run f := by
  funext a b
  exact collect_run _ _ _ _ (pairs_full A S base _ _)

/-- No validity hypothesis on a preliminary reply occurs in this statement. -/
theorem before_attachment
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (f : R.ShortAnswers t.rules)
    (hp : ValidShort f probe.body)
    (hv : ∀ q ∈ probe.visits f,
      ValidShort f (go q) → (Mixed.family R e X).Good ((Mixed.family R e X).next z q) ((go q).run f))
    (hc : ∀ i k, ValidShort f (row i k).body)
    (hr : ∀ i k, ∀ q ∈ (row i k).visits f,
      ValidShort f (go q) → (Mixed.family R e X).Good ((Mixed.family R e X).next z q) ((go q).run f)) :
    let r := probe.body.run f
    let T := series A S base y go row last r
    A.ExactCells S y ((collect N (pairs A S base)).run (T.answer f)) ∧
      Relative.Relations.Good A S base r := by
  refine ⟨?_,probe.valid f True.intro hp hv⟩
  rw [collected]
  exact fun i k => (row i k).valid f True.intro (hc i k) (hr i k)

theorem assemble_delivers
    (probe : Branch.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (many : 2 ≤ Fintype.card I) (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (hk : ∀ r h, ((Mixed.family R e X).label ((Mixed.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee calls : ℕ) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (f : R.ShortAnswers t.rules)
    (hf : ValidShort f
      (assemble A S base y go row last probe many hl hm hk fee calls finish sound).body)
    (hv : ∀ q ∈ (assemble A S base y go row last probe many hl hm hk fee calls finish sound).visits f,
      ValidShort f (go q) → (Mixed.family R e X).Good ((Mixed.family R e X).next z q) ((go q).run f)) :
    let r := probe.body.run f
    let T := series A S base y go row last r
    let cells := (collect N (pairs A S base)).run (T.answer f)
    A.ExactCells S y cells ∧ Relative.Relations.Good A S base r ∧
      (last r cells).child ∈
        (assemble A S base y go row last probe many hl hm hk fee calls finish sound).visits f := by
  let r := probe.body.run f
  let T := series A S base y go row last r
  let p := program fee A S base
  let cells := (collect N (pairs A S base)).run (T.answer f)
  change ValidShort f (probe.body.bind fun a =>
    (p.substitute (series A S base y go row last a).apply).bind fun b => .done (finish b)) at hf
  unfold ValidShort at hf
  rw [Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil] at hf
  have hp : Relative.Relations.Good A S base r :=
    probe.valid f True.intro (fun q h => hf q (List.mem_append_left _ h))
      (fun q h => hv q (List.mem_append_left _ h))
  have ht : ∀ q ∈ T.trace p f, T.good q (T.answer f q) :=
    T.valid p f (fun _ _ => True.intro) (fun q h => hf q (List.mem_append_right _ h))
      (fun q h => hv q (List.mem_append_right _ h))
  have he : T.trace p f = (pairs A S base).map Sum.inl ++ [.inr cells] := trace _ _ _ _ _
  refine ⟨?_,hp,?_⟩
  · intro i k
    have hm' := pairs_full A S base i k
    change answers ((collect N (pairs A S base)).run (T.answer f) i k).data = _
    rw [collect_run (T.answer f) _ _ _ hm']
    exact ht (.inl (i,k)) (by rw [he]; exact List.mem_append_left _ (List.mem_map_of_mem hm'))
  · change (last r cells).child ∈ probe.visits f ++ T.visits p f
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨.inr cells,by rw [he]; exact List.mem_append_right _ List.mem_cons_self,
      List.mem_cons_self⟩

end Script

end GI.Faithful.Ordinary.Frame.Quartic
