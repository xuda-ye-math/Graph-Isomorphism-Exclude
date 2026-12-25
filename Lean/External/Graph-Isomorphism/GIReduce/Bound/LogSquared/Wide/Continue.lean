module

public import GIReduce.Bound.LogSquared.Wide.Fragment

@[expose] public section


/-!
# Following a mixed recursive call by a short adaptive dialogue

All components run in the same root service. The initial fragment
and each reached follow-up may themselves involve mixed recursive
calls. Their traces concatenate in execution order and count repeated
requests with multiplicity.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Fragment

open GI.Tasks

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d width cap : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (reply (F := R) (c := C) (w := width) (u := cap)) x}
    {α β : Type} {I : Type*} {Ans : I → Type}
    {good : α → Prop} {valid : ∀ i, Ans i → Prop}
    {mass w c m r : ℕ}
    (P : Fragment go α good True mass 0 w c)
    (tail : α → Query Ans β)
    (L : ∀ i, Fragment go (Ans i) (valid i) True mass 0 m r)
    (f : Inputs R C width cap)

def continueWith : Dialogue R C width cap β :=
  P.body.bind fun a => (tail a).substitute (fun q => (L q).body)

def chainLog : List I :=
  (tail (P.body.run f)).requests (fun q => (L q).body.run f)

def chainVisits : List (B.Child x) :=
  P.visits f ++ (P.chainLog tail L f).flatMap (fun q => (L q).visits f)

theorem continueWith_run :
    (P.continueWith tail L).run f = (tail (P.body.run f)).run (fun q => (L q).body.run f) := by
  rw [continueWith,Query.run_bind,Query.run_substitute]
  rfl

theorem continueWith_requests :
    (P.continueWith tail L).requests f =
      P.body.requests f ++ (P.chainLog tail L f).flatMap (fun q => (L q).body.requests f) := by
  rw [continueWith,Query.requests_bind,Query.requests_substitute]
  rfl

theorem continueWith_correct {done : β → Prop}
    (he : ∀ a, good a → ∀ g, (∀ i ∈ (tail a).requests g, valid i (g i)) → done ((tail a).run g))
    (hf : Checks f (P.continueWith tail L))
    (hr : ∀ q ∈ P.chainVisits tail L f,
      Checks f (go q) → B.Good (B.next x q) ((go q).run f)) :
    done ((P.continueWith tail L).run f) := by
  unfold Checks at hf
  rw [P.continueWith_requests] at hf
  rw [P.continueWith_run]
  apply he _ (P.valid f True.intro
    (fun z hz => hf z (List.mem_append_left _ hz))
    (fun q hq => hr q (List.mem_append_left _ hq)))
  intro i hi
  exact (L i).valid f True.intro
    (fun z hz => hf z (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hz⟩)))
    (fun q hq => hr q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hq⟩)))

end GI.LogSquared.Wide.Fragment
end
