module

public import GIReduce.Bound.LogSquared.Principal.Schedule

@[expose] public section

/-!
# Composing a guarded adaptive series into a single fragment

All three prices use the same unrestricted reply transcript. The
caller can choose direct or equation mass for the parent.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Principal

open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d w u : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (reply (F := R) (c := C) (w := w) (u := u)) x)
    {I α : Type} {Reply : I → Type}

namespace Schedule

variable {go} (S : Schedule go Reply) (p : Query Reply α) (f : Inputs R C w u)

variable {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

def compose
    (hs : ∀ f, guard → S.Runs p f)
    (hc : ∀ f, guard → (∀ z ∈ S.trace p f, S.good z (S.answer f z)) →
      good (p.run (S.answer f)))
    (hw : ∀ f, guard → p.localCost (S.answer f) + ((S.trace p f).map S.work).sum ≤ work)
    (hn : ∀ f, guard → ((S.trace p f).map S.calls).sum ≤ calls)
    (hm : ∀ f, guard → ((S.trace p f).map (fun z => (S.mass z : ℝ)^4)).sum ≤
      (mass : ℝ)^4 + 32 * (eqns : ℝ)^4) :
    Fragment go α good guard mass eqns work calls where
  body := p.substitute S.apply
  visits := S.visits p
  valid f h hf hv := by
    rw [Query.run_substitute]
    exact hc f h (S.valid p f (hs f h) hf hv)
  localCost f h := by
    rw [Query.localCost_substitute]
    refine (Nat.add_le_add_left (S.list_cost f (S.trace p f) (hs f h)) _).trans ?_
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (hw f h) _
  requests f h := by
    rw [Query.requests_substitute]
    exact (S.list_length f (S.trace p f) (hs f h)).trans (Nat.add_le_add_right (hn f h) _)
  fourth f h := (S.list_fourth f (S.trace p f) (hs f h)).trans (hm f h)

end Schedule

namespace Port

variable {good : α → Prop} {guard : Prop} {mass : ℕ}

def trim (post : α → α) (hp : ∀ y, good y → good (post y))
    (p : B.Port x α good mass) : Fragment go α good guard mass 0 0 0 where
  body := (go p.child).bind (fun y => .done (post (cast p.result y)))
  visits _ := [p.child]
  valid f _ hf hr := by
    rw [Query.run_bind,Query.run]
    unfold Checks at hf
    rw [Query.requests_bind,Query.requests,List.append_nil] at hf
    exact hp _ (p.sound _ (hr _ List.mem_cons_self hf))
  localCost _ _ := by
    simp only [Query.localCost_bind,Query.localCost,zero_add,add_zero,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,le_refl]
  requests _ _ := by
    simp only [Query.requests_bind,Query.requests,List.append_nil,zero_add,add_zero,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,le_refl]
  fourth _ _ := by
    rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀
      (zero_le_one.trans (B.positive _)) p.small _) (by positivity)

end Port

end GI.LogSquared.Wide.Principal
