module

public import GIReduce.Abelian.Types.Recover

@[expose] public section

/-!
# Extracting the individual column stabilizers

The successful top fixes one target choice per row. The subgroup in
that cell, restricted to the original kernel, stabilizes precisely the
source column.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

def kernel : Option (GeneratorCoset G) → List H
  | none => []
  | some u => L.restricted u.generators

omit [H.Normal] in
theorem kernel_length (e : Option (GeneratorCoset G)) (m : ℕ)
    (h : ∀ u, e = some u → u.generators.length ≤ m) :
    (L.kernel e).length ≤ m + L.extra := by
  cases e with
  | none => exact Nat.zero_le _
  | some u => exact (L.restricted_length u.generators).trans (Nat.add_le_add_right (h u rfl) _)

variable {ρ} {a b : Index ρ H} {x y : V}

theorem entry_kernel {u : GeneratorCoset G}
    (he : u.solutions = table ρ H x y a b) (g : H) :
    g.val ∈ listGroup u.generators ↔ ρ.act g.val (column a x).val = (column a x).val := by
  have hu : u.rep ∈ table ρ H x y a b := he.le (mem_rightSet_self _ _)
  rw [← mul_mem_rightSet _ u.rep]
  change g.val * u.rep ∈ u.solutions ↔ _
  rw [he]
  have ht : (action ρ H).act a (g.val * u.rep) = b := by
    rw [RightAction.act_mul,fixes a g.property]
    exact hu.1
  change (_ ∧ ρ.act (g.val * u.rep) (column a x).val = (column b y).val) ↔ _
  rw [and_iff_right ht,ρ.act_mul,← hu.2]
  exact (ρ.vectors.actEquiv u.rep).injective.eq_iff

theorem local_kernel {e : Option (GeneratorCoset G)} {q : Q}
    (he : (GeneratorCoset.interpret e).solutions = table ρ H x y a b)
    (hq : q ∈ p.π '' table ρ H x y a b) (g : H) :
    g ∈ listGroup (L.kernel e) ↔ ρ.act g.val (column a x).val = (column a x).val := by
  cases e with
  | none =>
    obtain ⟨_,hg,_⟩ := hq
    have := he.ge hg
    contradiction
  | some u => exact (L.restricted_iff _ g).trans (entry_kernel he g)

end GI.Abelian.Types.Projection.Recovery
