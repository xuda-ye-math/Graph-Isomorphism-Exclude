module

public import GIReduce.LogSquared.Coordinates.Joined

@[expose] public section

/-!
# Exact table semantics without a fixed bound on the number of labels
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

namespace MatchTable

variable {G : Type} [Group G] {ρ : LinearRight E G V}
    (A : GI.Vector.Coordinates.Family ρ) (x y : V)

def entries : Table G A.I :=
  fun i j => {g | A.labels.act i g = j ∧ A.q j (ρ.act g x) = A.q j y}

theorem compatible : Compatible A.labels (entries A x y) where
  moves _ _ _ h := h.1
  ternary := by
    intro i i' j j' g h k hg hh hk
    refine ⟨A.labels.act_ternary hg.1 hh.1 hk.1,?_⟩
    have hm : A.labels.act j (h⁻¹*k) = j' := by
      rw [A.labels.act_mul,(A.labels.act_eq_iff _ _ _).mp hh.1,hk.1]
    have he := A.equal hm (hg.2.trans hh.2.symm)
    rw [← ρ.act_mul,← ρ.act_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at he
    exact he.trans hk.2

theorem match_iff (g : G) : g ∈ Matches A.labels (entries A x y) ↔ ρ.act g x = y := by
  constructor
  · intro hg
    apply A.joint
    funext i
    have he := (hg (A.labels.act i g⁻¹)).2
    rw [A.labels.inv_act] at he
    exact he
  exact fun h _ => ⟨rfl,congrArg _ h⟩

theorem entry_iff (i j : A.I) (g : G) :
    g ∈ entries A x y i j ↔
      ∃ hg : A.labels.act i g = j, A.transfer g hg (A.q i x) = A.q j y := by
  constructor
  · rintro ⟨hg,he⟩
    exact ⟨hg,(A.transfer_eq hg x).trans he⟩
  rintro ⟨hg,he⟩
  exact ⟨hg,(A.transfer_eq hg x).symm.trans he⟩

end MatchTable

end GI.LogSquared.Coordinates

