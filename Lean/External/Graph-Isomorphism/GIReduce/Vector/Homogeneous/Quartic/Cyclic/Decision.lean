module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Index
public import GIReduce.Vector.Homogeneous.Quartic.System.Copy
public import GIReduce.Vector.Homogeneous.Quartic.System.Decision
public import GIReduce.Abelian.Types.Ordinary.Quartic.Relative

@[expose] public section

/-!
# The terminal certificate for relative homogeneous tasks

The model witnesses are used only to prove the index bound. The cyclic
subgroup is normal in the full denoted group, regardless of the kernel
of the permutation cover.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Abelian.Types

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

theorem cyclic_cubic
    (h : ∀ (B : Subgroup A.G) [B.Normal], B ≤ A.top.ker → Subsingleton (Index A.linear B)) :
    ∃ D : Subgroup A.top.ker, (D.map A.top.ker.subtype).Normal ∧ IsCyclic D ∧
      Nat.clog 2 D.index ≤ 2^12 * (d + 2 + Nat.clog 2 (u+1))^3 := by
  obtain ⟨M,hf,hu⟩ := A.model
  have := M.finite
  have := M.simple.nontrivial
  have h1 (D : Subgroup A.top.ker) (hn : (D.map A.top.ker.subtype).Normal) :
      Subsingleton (Index M.action D) :=
    M.one_type_map D (h _ (Subgroup.map_subtype_le D))
  obtain ⟨D,hn,hc,hi⟩ := GI.Quartic.cyclic_of_one_type A.root_class hf M.action_simple
    (fun _ => rfl) h1
  rw [hu] at hi
  exact ⟨D,hn,hc,hi⟩

theorem cyclic_of_one_type
    (h : ∀ (B : Subgroup A.G) [B.Normal], B ≤ A.top.ker → Subsingleton (Index A.linear B)) :
    Nonempty (Split.Cyclic A.top.ker d u) := by
  obtain ⟨D,hn,hc,hi⟩ := A.cyclic_cubic h
  exact ⟨⟨D,hn,hc,hi.trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))⟩⟩

end GI.Vector.Homogeneous.Relative
