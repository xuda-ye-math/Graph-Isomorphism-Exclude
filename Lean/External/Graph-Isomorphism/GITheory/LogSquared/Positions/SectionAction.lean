module

public import GITheory.LogSquared.Positions.Tuple
public import GITheory.Algebra.Finite.FixedQuotient

@[expose] public section

/-!
# The two sections of a stable subspace
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V H T : Type} [Field E] [AddCommGroup V] [Module E V] [Group H]
    [Group T] (ρ : LinearRight E H V) (p : H →* T)

def Detect (n : ℕ) : Prop :=
  ∃ l : List V, l.length ≤ n ∧ ∃ t : T, ∀ g, (∀ v ∈ l, ρ.act g v = v) → p g ≠ t

theorem ker_iff (g : H) :
    g ∈ ρ.vectors.toPerm.ker ↔ ∀ v, ρ.act g v = v := by
  rw [MonoidHom.mem_ker,← inv_eq_one]
  exact ⟨fun h v => (ρ.vectors.inv_toPerm_apply g v).symm.trans (DFunLike.congr_fun h v),
    fun h => Equiv.Perm.ext fun v => (ρ.vectors.inv_toPerm_apply g v).trans (h v)⟩

variable (U : Submodule E V) (hU : ρ.Stable U)

def onSubspace : LinearRight E H U where
  act g := (ρ.act g).restrict (Submodule.map_le_iff_le_comap.mp (hU g).le)
  act_one x := Subtype.ext (ρ.act_one x)
  act_mul g h x := Subtype.ext (ρ.act_mul g h x)

theorem trivial_on_subspace {g : H} (hg : g ∈ (onSubspace ρ U hU).vectors.toPerm.ker)
    (v : V) (hv : v ∈ U) : ρ.act g v = v :=
  congrArg Subtype.val ((ker_iff _ g).mp hg ⟨v,hv⟩)

theorem trivial_on_quotient {g : H}
    (hg : g ∈ (ρ.quotient U hU).vectors.toPerm.ker) (v : V) : ρ.act g v - v ∈ U :=
  (ρ.fixed_iff U hU v g).mp ((ker_iff _ g).mp hg (U.mkQ v))

end Test

end GI.LogSquared.Positions
end

