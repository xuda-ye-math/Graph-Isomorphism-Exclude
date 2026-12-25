module

public import GIModel.Graph
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Sum

@[expose] public section

/-!
# Comparing two rooted components

The roots form one distinguished set in a disjoint union. Connectivity
forces a permutation taking the first root to the second to take the
whole first component to the whole second component.
-/

namespace GI.Graph

open SimpleGraph Sum

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def roots (r : V) (s : W) : Set (V ⊕ W) := {inl r, inr s}

@[simp] theorem roots_ncard (r : V) (s : W) : (roots r s).ncard = 2 :=
  Set.ncard_pair (by simp)

theorem degreeBound_sum [Finite V] [Finite W] {d : ℕ}
    (hG : DegreeBound G d) (hH : DegreeBound H d) : DegreeBound (G ⊕g H) d := by
  rintro (v | w)
  · rw [neighborSet_sum_inl]
    exact (Set.ncard_image_le).trans (hG v)
  · rw [neighborSet_sum_inr]
    exact (Set.ncard_image_le).trans (hH w)

/-- A rooted isomorphism and its inverse give a single involution. -/
def exchange (f : G ≃g H) : (G ⊕g H) ≃g (G ⊕g H) :=
  Iso.sumComm.comp (f.sumCongr f.symm)

@[simp] theorem exchange_inl (f : G ≃g H) (x : V) :
    exchange f (inl x) = inr (f x) := rfl

@[simp] theorem exchange_inr (f : G ≃g H) (y : W) :
    exchange f (inr y) = inl (f.symm y) := rfl

theorem exchange_involutive (f : G ≃g H) : Function.Involutive (exchange f) := by
  rintro (v | w) <;> simp

theorem exchange_preserves_roots {r : V} {s : W} (f : G ≃g H) (h : f r = s) (z : V ⊕ W) :
    exchange f z ∈ roots r s ↔ z ∈ roots r s := by
  subst s
  cases z <;> simp [roots, RelIso.symm_apply_eq]

section Restrict

variable {r : V} {s : W} (a : (G ⊕g H) ≃g (G ⊕g H))
  (ha : a (inl r) = inr s)

/-- A total projection. On the image of the left summand the fallback branch
is unreachable, by `map_left`. -/
def leftImage (s : W) (x : V) : W := Sum.elim (fun _ => s) id (a (inl x))

def rightPreimage (r : V) (y : W) : V := Sum.elim id (fun _ => r) (a.symm (inr y))

include ha in
theorem map_left (hG : G.Preconnected) (x : V) :
    a (inl x) = inr (leftImage a s x) := by
  have p : (G ⊕g H).Reachable (a (inl r)) (a (inl x)) :=
    ((hG r x).map Embedding.sumInl.toHom).map a.toHom
  rw [ha] at p
  unfold leftImage
  cases e : a (inl x) with
  | inl y =>
    rw [e] at p
    exact (not_reachable_sum_inl_inr y s p.symm).elim
  | inr y => rfl

include ha in
theorem preimage_right (hH : H.Preconnected) (y : W) :
    a.symm (inr y) = inl (rightPreimage a r y) := by
  have p : (G ⊕g H).Reachable (a.symm (inr s)) (a.symm (inr y)) :=
    ((hH s y).map Embedding.sumInr.toHom).map a.symm.toHom
  rw [← ha, RelIso.symm_apply_apply] at p
  unfold rightPreimage
  cases e : a.symm (inr y) with
  | inr x =>
    rw [e] at p
    exact (not_reachable_sum_inl_inr r x p).elim
  | inl x => rfl

/-- Read the desired witness directly from the given root transporter. -/
def restrictExchange (ha : a (inl r) = inr s) (hG : G.Preconnected)
    (hH : H.Preconnected) : G ≃g H where
  toEquiv := {
    toFun := leftImage a s
    invFun := rightPreimage a r
    left_inv := by
      intro x
      apply (@Sum.inl.inj V W)
      rw [← preimage_right a ha hH, ← map_left a ha hG, RelIso.symm_apply_apply]
    right_inv := by
      intro y
      apply (@Sum.inr.inj V W)
      rw [← map_left a ha hG, ← preimage_right a ha hH, RelIso.apply_symm_apply] }
  map_rel_iff' := by
    intro x y
    have e := a.map_adj_iff (v := inl x) (w := inl y)
    rw [map_left a ha hG, map_left a ha hG, sum_adj_inr, sum_adj_inl] at e
    exact e

theorem restrictExchange_root (hG : G.Preconnected) (hH : H.Preconnected) :
    restrictExchange a ha hG hH r = s := by
  change leftImage a s r = s
  unfold leftImage
  rw [ha]
  rfl

end Restrict

/-- The existential test only needs one direction of root transport because
the preserved pair has exactly two elements. -/
theorem rootPair_iff (hG : G.Preconnected) (hH : H.Preconnected) (r : V) (s : W) :
    (∃ a : (G ⊕g H) ≃g (G ⊕g H), (∀ z, a z ∈ roots r s ↔ z ∈ roots r s) ∧
      a (inl r) = inr s) ↔ ∃ f : G ≃g H, f r = s := by
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨restrictExchange a ha hG hH, restrictExchange_root a ha hG hH⟩
  · rintro ⟨f, hf⟩
    exact ⟨exchange f, exchange_preserves_roots f hf, by simp [hf]⟩

/-- It suffices to fix a single root on the first side and try every root on the second. -/
theorem tryRoots_iff (hG : G.Preconnected) (hH : H.Preconnected) (r : V) :
    (∃ s : W, ∃ a : (G ⊕g H) ≃g (G ⊕g H), (∀ z, a z ∈ roots r s ↔ z ∈ roots r s) ∧
      a (inl r) = inr s) ↔ Nonempty (G ≃g H) := by
  simp only [rootPair_iff hG hH]
  exact ⟨fun ⟨_, f, _⟩ => ⟨f⟩, fun ⟨f⟩ => ⟨f r, f, rfl⟩⟩

end GI.Graph
