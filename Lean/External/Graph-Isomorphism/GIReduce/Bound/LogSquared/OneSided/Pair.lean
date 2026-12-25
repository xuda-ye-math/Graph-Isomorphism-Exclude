module

public import GIReduce.Bound.LogSquared.OneSided.Steps

@[expose] public section

/-!
# Binary intersections and iterative constraints on a complete left side
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
variable (hd : 1 ≤ d)

include hd in
theorem meet (R : Numbered k s G) (hk : 1 ≤ k) (r : Rates) (t : Tables.Input G)
    {a b : Answer G} (ha : Stable μ.ker (GeneratorCoset.interpret a).solutions) :
    SoundAt d μ (Pair.meet R hk r t a b) := by
  cases a <;> cases b <;> try exact charge (done _)
  rename_i a b
  intro f hf q hq
  apply hf q hq
  simp only [Pair.meet,Pair.send,Query.requests,List.mem_singleton] at hq
  subst q
  refine ⟨hd,le_trans ?_ (pair_contains hk a b a ((stable_iff _ _).mp ha _ rfl))⟩
  intro x hx
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hx
  apply (Wreath.map_kernel _ _).mpr
  exact ⟨fun i => MonoidHom.mem_ker.mpr (Prod.ext (hb i)
    (Subtype.ext (Subsingleton.elim (α := Equiv.Perm (Fin 0)) _ _))),ho⟩

include hd in
theorem conjunction (R : Numbered k s G) (hk : 1 ≤ k) (r : Rates) (t : Tables.Input G)
    (l : List (Answer G)) (h : ∀ a ∈ l, Stable μ.ker (GeneratorCoset.interpret a).solutions) :
    SoundAt d μ (Listed.conjunction R r t hk l) := by
  induction l with
  | nil => exact charge (done _)
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [Listed.conjunction]
    exact bind (ih h.2) fun _ _ => meet hd R hk r t h.1

include hd in
theorem impose (S : Scope R H) (hk : 1 ≤ k) (r : Rates) (t : Tables.Input G)
    (hi : μ.ker ≤ S.embed.range) (l : List (Answer H))
    (h : ∀ a ∈ l, Stable (μ.ker.comap S.embed) (GeneratorCoset.interpret a).solutions) :
    SoundAt d μ (S.impose r t hk l) := by
  refine charge (post (conjunction hd R hk r t _ ?_))
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [S.send_exact]
  rintro _ v ⟨x,hx,rfl⟩ hv
  obtain ⟨y,rfl⟩ := hi hv
  refine ⟨y*x,?_,map_mul _ _ _⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact Orbit.start_exact _ _
  exact h z hz hx hv

end GI.LogSquared.Wide.OneSided
end
