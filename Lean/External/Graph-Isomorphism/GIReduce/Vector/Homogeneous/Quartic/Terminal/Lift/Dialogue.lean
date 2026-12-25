module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Call

@[expose] public section

/-!
# Adaptive transport on a common cover

Every occurrence is sent in its original position and charged once.
Validity uses only answers to the issued questions. The trace and
cost identities hold even when the answer function is arbitrary.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables GI.Bound

variable {G H L α : Type} [Group G] [Group H] [Group L] {k s d n n' : ℕ}
    {r r' : Rates} (R : Numbered k s G) (T : Numbered k s H) (i : G →* H)
    (q : Dialogue d r n' G k α)

def transport (r' : Rates) (n : ℕ) : Dialogue d r' n H k α :=
  q.substitute (resolve R T i r' n)

variable (hs : Singles q) (f : ∀ u : Call d r' n H k, u.val.Reply)

include hs

theorem allowed (g : ∀ w : Call d r n' G k, w.val.Reply) (w : Call d r n' G k)
    (hw : w ∈ q.requests g) : w.val.problem.q = 1 ∧ w.val.extra.degree = 0 := by
  obtain ⟨hk,a,b,he⟩ := hs g w hw
  rw [he]
  exact ⟨rfl,rfl⟩

theorem correct (μ : H →* L) (hi : Function.Injective i) (hf : μ.ker ≤ i.range)
    {good : α → Prop} (hv : Sound (fun w => Projected s (μ.comp i) w.val) q good) :
    Sound (fun u => Projected s μ u.val) (transport R T i q r' n) good := by
  intro g hg
  rw [transport, Query.run_substitute]
  rw [transport, Query.requests_substitute] at hg
  apply hv
  intro w hw
  apply valid R T i w g μ hi hf (allowed q hs _ w hw)
  exact fun u hu => hg u (List.mem_flatMap.mpr ⟨w, hw, hu⟩)

theorem requests :
    ((transport R T i q r' n).requests f).map Call.val =
      (q.requests (Query.induced (resolve R T i r' n) f)).map (fun w => rebase i w.val) := by
  rw [transport, Query.requests_substitute, List.map_flatMap, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro w hw
  rw [resolve, dite_eq_left (allowed q hs _ w hw)]
  rfl

theorem pairs : Singles (transport R T i q r' n) := by
  intro g u hu
  have hm := List.mem_map_of_mem (f := Call.val) hu
  rw [requests R T i q hs g] at hm
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
  obtain ⟨hk,a,b,he'⟩ := hs _ _ hw
  exact ⟨hk,a.project i,b.project i,he.symm.trans (by rw [he',pair])⟩

theorem localCost :
    (transport R T i q r' n).localCost f =
      q.totalCost (Query.induced (resolve R T i r' n) f)
        (fun w => charge R T i w.val r.operation) := by
  rw [transport, Query.localCost_substitute, Query.totalCost]
  apply congrArg (Nat.add _)
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  rw [resolve, dite_eq_left (allowed q hs _ w hw), Query.localCost, Query.localCost,
    Query.localCost, Nat.add_zero]

end GI.Vector.Homogeneous.Terminal.Lift
