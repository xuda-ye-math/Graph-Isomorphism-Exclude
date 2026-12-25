module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.Routes
public import GIReduce.Auxiliary.SingleExponential.Components.Table

@[expose] public section

/-!
# Merging the restored cosets of a parent pair

A branch contributes exactly the successful labels with its prescribed
offset. The repeated padding branches do not change the union.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Routes

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Position.Batches GI.Position.BudgetTest GI.Tables

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable {s : ℕ} {G : Type} [Group G] (D : Deck G) (u : G →* Equiv.Perm (Fin s))
    (hu : Function.Injective u) (i j : D.Index)
    (r : Slot s → Answer (N D i))

def shifted (z : Slot s) : Answer G :=
  Result.shift (N D i).subtype (offset D i j z) (r z)

def merge : Answer G :=
  shorten groupMember (GeneratorCoset.merge (List.ofFn (shifted D i j r)))

variable {T : Set G} (P : G → Prop)
    (entry : ∀ g, g ∈ T ↔ D.action.act i g = j ∧ P g)
    (exact : ∀ z, answers (r z) = {k : N D i | P (k.val * offset D i j z)})

include hu entry exact

theorem union :
    (⋃ b ∈ List.ofFn (shifted D i j r), (GeneratorCoset.interpret b).solutions) = T := by
  let : Finite G := Finite.of_injective u hu
  have h (z : Slot s) : answers (shifted D i j r z) =
      (fun k : N D i => k.val * offset D i j z) ''
        {k : N D i | P (k.val * offset D i j z)} := by
    rw [shifted, Result.shift_exact, exact z]
    rfl
  ext g
  rw [Set.mem_iUnion₂, entry]
  constructor
  · rintro ⟨b, hb, hg⟩
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hb
    change g ∈ answers (shifted D i j r z) at hg
    rw [h] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    exact ⟨acts D i j z k, hk⟩
  rintro ⟨hm, hp⟩
  obtain ⟨z, k, rfl⟩ := covers D u hu i j hm
  refine ⟨shifted D i j r z, List.mem_ofFn.mpr ⟨z,rfl⟩,?_⟩
  change _ ∈ answers (shifted D i j r z)
  rw [h]
  exact ⟨k,hp,rfl⟩

theorem merge_exact (ht : TernaryClosed T) : answers (merge D i j r) = T := by
  have h := union D u hu i j r P entry exact
  rw [merge, shorten_exact groupMember groupMember_spec]
  exact (GeneratorCoset.merge_correct _ (h.symm ▸ ht)).trans h

omit entry exact in
theorem short (b : GeneratorCoset G) (h : merge D i j r = some b) :
    b.generators.length ≤ (s + 1) ^ 2 := by
  let : Finite G := Finite.of_injective u hu
  unfold merge shorten at h
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
  have hlen := compressWith_length u hu groupMember_spec c.generators
  rw [Nat.card_fin, ← pow_two] at hlen
  exact hlen.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Routes
