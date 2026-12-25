module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Natural
public import GIReduce.Auxiliary.SingleExponential.Operators.Probes

@[expose] public section

/-!
# Covariance for the supported derived groups
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Auxiliary.SingleExponential.Recursion
open Centers


variable {G : Type} [Group G] {N : Subgroup G}
    {K C V : Type} [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V] {B : Coefficients K N C} {P : Anchor B V}

theorem probe_natural {s : ℕ} (p : Parts G s (Fin 3)) [Finite K] [Finite C]
    (P : Anchor B V) (rev : Bool) (i : Fin 3) : Natural (probe p P rev i) := by
  apply projected_natural
  intro k τ e
  have keep : ∀ g ∈ slice p N {i}, τ g ∈ slice p N {i} := by
    intro g hg
    change (τ g).val ∈ p.block {i}
    rw [e]
    exact Subgroup.Normal.conj_mem g.val (show g.val ∈ p.block {i} from hg) k
  suffices side p N {i} ≤ (side p N {i}).comap τ from fun _ h => this h
  apply Subgroup.commutator_le.mpr
  intro g hg h hh
  rw [Subgroup.mem_comap,map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (keep _ hg) (keep _ hh)

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
