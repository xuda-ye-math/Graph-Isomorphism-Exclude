module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Price

@[expose] public section

/-!
# The denominator check in a restricted group

Injectivity of the cover embedding converts containment in its image
to containment of the restricted kernel. The member queries have a
polynomial bound in the domain size alone.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.FiniteAlgebra.Dispatch.Cost.Power

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}

theorem Subframe.permits_kernel (i : Subframe N μ M) (l : List N.G)
    (hl : listGroup l = μ.ker) (s : List M.G) :
    i.permits l s ↔ (μ.comp i.into).ker ≤ listGroup s := by
  rw [i.permits_iff l hl s]
  constructor
  · intro h g hg
    obtain ⟨x,hx,he⟩ := h (show i.into g ∈ μ.ker from hg)
    exact i.inj he ▸ hx
  intro h g hg
  obtain ⟨x,rfl⟩ := i.full hg
  exact ⟨x,h hg,rfl⟩

namespace Descent

private theorem raise {B : Base} {a k r : ℕ} [h : Bound B a k] (he : k ≤ r) :
    a ≤ B.value^r :=
  h.bound.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) he)

theorem checks_bound {m : ℕ} (hn : 16 ≤ n) (hm : m ≤ n^6) :
    checks m ≤ n^256 := by
  let B : Base := ⟨n,hn⟩
  let _ : Bound B m 6 := ⟨hm⟩
  unfold checks
  apply raise (B := B)
  decide

end Descent
end GI.Vector.Homogeneous.Terminal
