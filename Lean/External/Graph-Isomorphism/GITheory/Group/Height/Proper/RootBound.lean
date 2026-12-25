module

public import GITheory.Group.Height.Proper.Growth
public import GITheory.Group.Classification.Root

@[expose] public section

/-!
# Bounded generation and automorphisms for every bounded-root model

Only the additive root, its square scalars and the order bound are needed.
In particular there is no SL₂ assumption in the twisted families.
-/

namespace GI.Simple.BoundedRoot

universe u v

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] {b : ℕ}

theorem generators (h : BoundedRoot.{u,v} T b) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ xs.length ≤ 2+2*b := by
  rcases h with hs|⟨F,_,_,ht,hf⟩
  · obtain ⟨xs,hg,hb⟩ := log_generators hs
    exact ⟨xs,hg,by omega⟩
  obtain ⟨s⟩ := Height.Proper.Seed.exists_seed hf
  exact s.generators ht

theorem aut_power (h : BoundedRoot.{u,v} T b) :
    Nat.card (MulAut T) ≤ Nat.card T ^ (2+2*b) := by
  obtain ⟨xs,hg,hb⟩ := h.generators
  exact aut_generators xs hg hb

end GI.Simple.BoundedRoot
