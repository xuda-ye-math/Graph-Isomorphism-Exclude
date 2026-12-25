module

public import GIReduce.LogSquared.Positions.PrefixSave

@[expose] public section

/-!
# All product generators from the bottom-up prefix table
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

variable (P : Check A K)

open GI.Tables.Subset Coupling

variable (D : Data A K) (N : ℕ) (hd : Correct A f P D N)
    (service : ∀ p : Pair (G × K), p.Reply)

variable {n : ℕ} {c : Cache A K}
  (hs : 0 < n → Good A f P D N (n-1) c)
  {x : A.Frame} (hx : A.length x + n ≤ N)

variable [DecidableEq A.Frame] [DecidableEq G]

def build : ℕ → Plan (G × K) (Cache A K)
  | 0 => layer A D N 0 (fun _ _ => none)
  | d+1 => (build d).bind (layer A D N (d+1))

include hd in
theorem build_good (hp : Law A P) (d : ℕ) :
    Good A f P D N d ((build A D N d).run service) := by
  induction d with
  | zero =>
    rw [build]
    exact layer_good A f P D N hd service (fun h => False.elim (by omega)) hp
  | succ d ih =>
    rw [build,Query.run_bind]
    exact layer_good A f P D N hd service (n := d+1) (c := (build A D N d).run service) (fun _ => ih) hp

def solve : Plan (G × K) (Result (G × K)) :=
  (build A D N N).bind fun l =>
    .done (GeneratorCoset.merge ((D.reps ([],[]) none).map (l ([],[]))))

include hd in
theorem solve_exact (hp : Law A P) :
    answers ((solve A D N).run service) = {g | ∀ x, A.length x ≤ N → ∀ i, P g x i} := by
  have he (g : G × K) := root_iff A P N g
  rw [solve,Query.run_bind,Query.run]
  refine (union_map _ _ _ (root_closed A P hp N) ?_).trans (Set.ext he)
  intro g
  have h := build_good A f P D N hd service hp N ([],[]) (by simp [Named.length])
  constructor
  · rintro ⟨w,hw,hg⟩
    exact ((h w hw g).mp hg).2
  intro hg
  obtain ⟨w,hw,ht⟩ := hd.cover ([],[]) (by simp [Named.length]) none g.1
  exact ⟨w,hw,(h w hw g).mpr ⟨ht,hg⟩⟩

end Prefix

end Mixed
end GI.LogSquared.Positions
end

