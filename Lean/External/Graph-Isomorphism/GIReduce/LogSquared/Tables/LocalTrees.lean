module

public import GIReduce.LogSquared.Tables.FiberBound

@[expose] public section

/-!
# Installing the transitive calculation at every source tag

A singleton uses the entire image. A small fiber uses one point
stabilizer. Only larger fibers call for a further refinement.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {s b B E w : ℕ} (R : Numbered b s G) (main : CFSG) (hs : F.Genuine ρ)
    (hb : 1 ≤ B) (he : n ≤ E) (hw : CFSG.Scale.outerPower+1 ≤ w)

abbrev tree {j : ℕ} (a : (F.tags ρ j).Index) (B E : ℕ) :=
  Refinement (onRows (F.localAction ρ a) (F.designated ρ a)) (F.first ρ a) B E

abbrev LargeTrees (B E : ℕ) :=
  ∀ j, j < k → ∀ a : (F.tags ρ j).Index, B < F.width ρ a → F.tree ρ a B E

def install (trees : F.LargeTrees ρ B E) : F.Sites ρ B E ((n+2)^w) := by
  intro j hj a
  let R' := (Scope.stabilizer R (F.tags ρ j).tableAction a).base
  have hp := F.width_pos ρ a
  have hu := F.width_le ρ a
  by_cases hn : F.width ρ a = 1
  · exact singleton R' (F.localAction ρ a) hn hb (hp.trans (hu.trans he))
      (Nat.one_le_pow _ _ (by omega))
  refine ⟨F.designated ρ a,F.first ρ a,F.designated_transitive ρ a,?_,
    F.tagged_index ρ a main hs (by omega) hw⟩
  by_cases h : F.width ρ a ≤ B
  · exact direct (partList R' _ (F.designated ρ a)) _ _ h (hu.trans he)
  exact trees j hj a (Nat.lt_of_not_ge h)

def narrow (hn : n ≤ B) : F.LargeTrees ρ B E :=
  fun _ _ a h => False.elim ((Nat.not_lt.mpr ((F.width_le ρ a).trans hn)) h)

end Parts
end Flags
end GI.LogSquared.Star
