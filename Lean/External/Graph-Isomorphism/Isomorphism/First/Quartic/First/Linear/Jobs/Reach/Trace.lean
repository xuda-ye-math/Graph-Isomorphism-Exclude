module

public import Isomorphism.First.Quartic.Ordinary.Provenance.Linear
public import GIReduce.Abelian.Types.Ordinary.Quartic.Callback

@[expose] public section

/-!
# Saved probes in actual preliminary calls

Only marks on the executed series matter. The suffix description
of the last preliminary mark identifies its saved value with the
reply from one earlier probe. Correctness of this reply suffices.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe n i

private theorem through_trace {d : ℕ} {j : Internal d} {R : Ordinary.Frame j} {C : Rules}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    {go : 𝔅.Calls (fun z : R.Request C => z.val.Reply) z}
    {I α : Type} {Reply : I → Type} {f : R.ShortAnswers C}
    {S : GI.Tasks.Branch.Series go Reply} {p : Query Reply α}
    {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    {hs : ∀ f, guard → S.Runs p f}
    {hc : ∀ f, guard → (∀ z ∈ S.trace p f, S.good z (S.answer f z)) →
      good (p.run (S.answer f))}
    {hw : ∀ f, guard → p.localCost (S.answer f) + ((S.trace p f).map S.work).sum ≤ work}
    {hn : ∀ f, guard → ((S.trace p f).map S.calls).sum ≤ calls}
    {hm : ∀ f, guard → ((S.trace p f).map (fun z => (S.mass z : ℝ)^4)).sum ≤
      (mass : ℝ)^4 + 32 * (eqns : ℝ)^4}
    {keep : 𝔅.Child z → Prop}
    (h : ∀ i ∈ S.trace p f, (S.part i).Honors f keep) :
    (S.compose (good := good) p hs hc hw hn hm).Honors f keep := by
  intro y hy
  change y ∈ S.visits p f at hy
  obtain ⟨i,hs,hi⟩ := List.mem_flatMap.mp hy
  exact h i hs y hi

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)
    {c : Rules} {r : Tables.Rates} (H : Matching.Support c r Available.extent j)
    (T : Tables.Reduction r d) {u : Internal d} {R : Ordinary.Frame u} {C : Rules}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    {p : Monomial} {e : ℕ} (scope : R.Raised F p e)
    (permit : RulesWithin u (Raised.TopService.budget c p e) C)
    (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)
    (A : q.LinearPorts F hu ha 𝔅 z) (ht : T.Correct) (hp : T.Priced)
    (f : R.ShortAnswers C) (I : 𝔅.Child z → Prop)
    (cmp : ∀ a s t, I (A.compare a s t).child) (probe : ∀ a, I (A.probe a).child)
    (pre : ∀ b y hy, q.ProbeGood F hu ha b → I (A.preliminary b y hy).child)
    (good : ∀ w, 𝔅.Good (𝔅.next z w) ((go w).run f))

include cmp probe pre good

theorem mark_seen (x : q.leaf.frame.V) (m : q.Mark F hu ha)
    (seen : m ∈ (q.raisedSeries F hu ha he H T scope permit go A ht hp).trace
      (q.runStamped F hu ha he x) f) :
    ((q.raisedSeries F hu ha he H T scope permit go A ht hp).part m).Honors f I := by
  rcases m with ⟨m,b⟩
  cases m with
  | compare a s t =>
    intro w hw
    obtain rfl := List.mem_singleton.mp (show w ∈ [(A.compare a s t).child] from hw)
    exact cmp a s t
  | probe a =>
    intro w hw
    obtain rfl := List.mem_singleton.mp (show w ∈ [(A.probe a).child] from hw)
    exact probe a
  | table => exact fun _ hw => (List.not_mem_nil hw).elim
  | preliminary y =>
    change (q.preliminaryPart F hu ha he go A r b y).Honors f I
    dsimp only [preliminaryPart]
    by_cases hy : q.LinearFits F hu ha y
    · erw [dite_eq_left hy]
      intro w hw
      obtain rfl := List.mem_singleton.mp (show w ∈ [(A.preliminary b y hy).child] from hw)
      exact pre b y hy (q.callback_probe F hu ha he H T scope permit go A ht hp
        x f b y seen (good _))
    · erw [dite_eq_right hy]
      exact fun _ hw => (List.not_mem_nil hw).elim

set_option maxHeartbeats 600000 in
theorem linear_seen (x : q.leaf.frame.V) (hx : q.leaf.job.origin = some x) (guard : Prop) :
    (q.raisedLinearFragment F hu ha he H T scope permit go A ht hp x hx guard).Honors f I := by
  unfold raisedLinearFragment
  apply Branch.Fragment.Honors.price
  apply Branch.Fragment.Honors.charge
  dsimp only [raisedController]
  apply through_trace
  exact q.mark_seen F hu ha he H T scope permit go A ht hp f I cmp probe pre good x

end GI.Faithful.Ordinary.Elementary.Task
