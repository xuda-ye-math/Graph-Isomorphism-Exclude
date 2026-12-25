module

public import GIReduce.LogSquared.Tables.Assemble

@[expose] public section

/-!
# Solving the table on the original rows

The route starts at the empty name. Only the input table is copied
into this level, and its row constraints are interpreted on the
original domain. No product-action kernel is factored out of the answer.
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

variable (S : F.Sites ρ B E W) {s d b : ℕ} (R : Numbered b s G)
    {I : Interface d} (hg : Port I B μ) (rels : List G) (hrels : listGroup rels = μ.ker)
    (c : Cells G n) (f : Reply I)

def listed : Solver I (Answer G) :=
  follow R hg rels hrels (F.route ρ hk ht hf hr S) (leaves (F.bottom ρ) c)

theorem listed_exact (hc : Rectangle (entries c)) (hs : Row.Rows μ.ker c)
    (h : Valid f (F.listed ρ hk ht hf hr S R hg rels hrels c)) :
    Exact ((F.listed ρ hk ht hf hr S R hg rels hrels c).run f) (Matches ρ (entries c)) := by
  rw [← leaves_exact (F.bottom ρ) c]
  apply follow_exact R hg rels hrels (F.route ρ hk ht hf hr S) _ f
    (fun i g => g ∈ entries c i (ρ.act i g)) (leaves_rectangle _ _ hc)
    (fun i j => hs ((F.bottom ρ).parent i) ((F.bottom ρ).parent j)) _ h
  intro i g
  rw [F.bottom_rows]
  change g ∈ entries c ((F.bottom ρ).parent i)
    ((F.bottom ρ).parent ((F.nodes ρ 0).tableAction.act i g)) ↔ _
  rw [(F.bottom ρ).respects]
  simp only [Set.mem_singleton_iff,forall_eq]

theorem listed_rate {a w e : ℕ} (he : E ≤ (n+2)^a) (hw : W ≤ (n+2)^w)
    (hb : 1 ≤ B) (hd : B ≤ (d+2)^e) (hc : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := F.listed ρ hk ht hf hr S R hg rels hrels c
    Budget ((d+2)^e) s ((n+2)^(routePower a w)) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches ρ (entries c))) := by
  have h := follow_budget R hg rels hrels (F.route ρ hk ht hf hr S) (leaves (F.bottom ρ) c) f hb
  refine ⟨⟨h.1.trans (route_count hk le_rfl he hw),?_⟩,follow_size R hg rels hrels
    (F.route ρ hk ht hf hr S) _ f,F.listed_exact ρ hk ht hf hr S R hg rels hrels c f hc hs⟩
  intro x hx
  exact I.mono hd (h.2 x hx)

end Parts
end Flags
end GI.LogSquared.Star
