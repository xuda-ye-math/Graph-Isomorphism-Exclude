module

public import GIReduce.LogSquared.Tables.Endpoints

@[expose] public section

/-!
# Construction of the complete route

Only the transitive calculation on each tagged fiber remains to be
specified. The incidence actions, projections, cover and kernel tests
are all determined by the two input actions and the factor lists.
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

variable {μ : G →* L} {B E W : ℕ} (hk : 2^k ≤ n)
    (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)

abbrev Sites (B E W : ℕ) :=
  ∀ j, j < k → ∀ a, Site ((F.middle ρ j).layer.children a).action B E W

variable (S : F.Sites ρ B E W)

def finish {m : ℕ} (α : RightAction G (Fin m)) (D : Fin m → Set (Fin n)) (hm : m = 1) :
    Route μ (Fin n) B E W ((n+2)^3) α D 0 := by
  subst m
  exact .root α D

def routeFrom (h j : ℕ) (hj : j + h = k) :
    Route μ (Fin n) B E W ((n+2)^3) (F.nodes ρ j).tableAction (F.nodes ρ j).rows h := by
  induction h generalizing j with
  | zero =>
    have e : j = k := hj
    subst j
    exact finish _ _ (F.top_count ρ ((Nat.two_pow_pos _).trans_le hk) ht)
  | succ h ih =>
    have e : j < k := by omega
    exact .step (F.down ρ e).layer (F.middle ρ j).layer (F.lift ρ j).layer
      (F.coverage ρ e) (F.edge_kernel ρ j μ.ker hf hr) (S j e)
      (F.edge_bound ρ j hk) (ih (j+1) (by omega))

def route := F.routeFrom ρ hk ht hf hr S k 0 (Nat.zero_add k)

end Parts
end Flags
end GI.LogSquared.Star
