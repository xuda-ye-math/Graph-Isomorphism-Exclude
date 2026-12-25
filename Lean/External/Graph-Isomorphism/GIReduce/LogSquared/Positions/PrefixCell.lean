module

public import GIReduce.LogSquared.Positions.PrefixMerge

@[expose] public section

/-!
# Intersecting the named positions at one prefix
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

def cell (n : ℕ) (c : Cache A K) (x : A.Frame) (w : G) :=
  (Query.visit (localPlan A D n c x w) D.indices).bind fun l =>
    Coupling.combine (atom A D x none w) l

include hd hs hx in
theorem cell_iff (hp : Law A P) {w : G} (hw : w ∈ D.reps x none) (g : G × K) :
    g ∈ answers ((cell A D n c x w).run service) ↔
      w⁻¹*g.1 ∈ locked A f x ∧ Full A P n g x := by
  rw [cell,Query.run_bind,Query.visit_run,combine_iff,atom_iff A f P D N hd (by omega) _ hw,
    List.forall_mem_map,full_iff]
  simp only [local_exact A f P D N hd service hs hx hp]
  constructor
  · exact fun ⟨⟨hg,hu⟩,h⟩ => ⟨hg,hu,fun i => (h i (hd.indices i)).2⟩
  · exact fun ⟨hg,hu,h⟩ => ⟨⟨hg,hu⟩,fun i _ => ⟨hg,h i⟩⟩

structure Bounds (b t : ℕ) : Prop where
  reps : ∀ x, A.length x ≤ N → ∀ i, (D.reps x i).length ≤ b
  letters : ∀ i, (D.letters i).length ≤ t

variable {b t : ℕ} (hb : Bounds A D N b t)
include hb hx in
theorem local_count (c : Cache A K) (w : G) (i : I) :
    ((localPlan A D n c x w i).requests service).length ≤ b*t := by
  rw [localPlan,Query.requests_bind,Query.requests,List.append_nil]
  refine (Query.visit_count _ _ _ (n := t)
    (fun u _ => (arrow_count A D service n c x i u).trans (hb.letters i))).trans ?_
  exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (hb.reps x (by omega) _))

include hb hx in
theorem cell_count (c : Cache A K) (w : G) :
    ((cell A D n c x w).requests service).length ≤ D.indices.length*(b*t+1) := by
  rw [cell,Query.requests_bind,List.length_append,Nat.mul_add,Nat.mul_one]
  refine Nat.add_le_add (Query.visit_count _ _ _ (fun i _ =>
    local_count A D N service hx hb c w i)) ?_
  rw [Query.visit_run]
  exact (combine_count _ _ _).trans (by rw [List.length_map])

end Prefix

end Mixed
end GI.LogSquared.Positions
end

