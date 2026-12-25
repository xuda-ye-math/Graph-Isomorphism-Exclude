module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Decision
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Local

@[expose] public section

/-!
# Passing the two local tests to a single model copy

The subgroup selected by a relative core is retained verbatim. Successful
tests do not require extracting a new subgroup from an existence theorem.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Abelian.Types GI.Quartic

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

theorem cyclic_of_core {D E : Subgroup A.top.ker} [D.Normal] (h : RelativeCore A.top.ker D E)
    (hD : Subsingleton (Index A.linear (D.map A.top.ker.subtype)))
    (hB : Subsingleton (Index A.linear ((residualTest D E).map A.top.ker.subtype))) :
    IsCyclic D ∧ Nat.clog 2 D.index ≤ 2^20 * (d + 2 + Nat.clog 2 (u+1))^4 := by
  obtain ⟨M,hf,hu⟩ := A.model
  have := M.finite
  have := M.simple.nontrivial
  obtain ⟨hc,hi⟩ := h.local_cyclic A.root_class hf M.action_simple (fun _ => rfl)
    (M.one_type_map D hD) (M.one_type_map _ hB)
  rw [hu] at hi
  exact ⟨hc,hi.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))⟩

end GI.Vector.Homogeneous.Relative
