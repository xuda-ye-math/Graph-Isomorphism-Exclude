module

public import GIReduce.LogSquared.Positions.TreeTest

@[expose] public section

/-!
# Solving a cyclic call on a small full label group by a bounded scan
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Stack
variable {F S V C : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (ρ : ProjectiveRight F S V) {m n : ℕ} (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
    (comm : ∀ g x (c : C), ρ.act g (op c • x) = op c • ρ.act g x) (x y : V)

variable [DecidableEq F] [DecidableEq S] (s : List S) (cap : ℕ)

def hits : List (GeneratorCoset S) :=
  ((GI.Position.Batches.Mixed.enumerate s cap).filter (test ρ a b x y)).map fun g => ⟨[],g⟩

variable [Finite S] (hs : listGroup s = ⊤) (hc : Nat.card S ≤ cap)

include hs hc in
theorem hits_exact :
    (⋃ z ∈ hits ρ a b x y s cap, z.solutions) = mixedSet ρ C x y := by
  have point (g h : S) : h ∈ (⟨[],g⟩ : GeneratorCoset S).solutions ↔ h = g := by
    change h*g⁻¹ ∈ listGroup ([] : List S) ↔ _
    simp [listGroup,mul_inv_eq_one]
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨c,hl,hg⟩
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hl
    rw [(point _ _).mp hg]
    exact (test_iff ρ a b x y h).mp (List.mem_filter.mp hh).2
  · intro h
    exact ⟨⟨[],g⟩,List.mem_map.mpr ⟨g,List.mem_filter.mpr
      ⟨GI.Position.Batches.Mixed.enumerate_complete s cap hc hs g,
       (test_iff ρ a b x y g).mpr h⟩,rfl⟩,(point g g).mpr rfl⟩

variable {X : Type} [Fintype X] [DecidableEq X] (D : GI.Service.Domain S X)

def scan (hs : listGroup s = ⊤) (hc : Nat.card S ≤ cap)
    (comm : ∀ g x (c : C), ρ.act g (op c • x) = op c • ρ.act g x) :
    Reply (mixedSet ρ C x y) := by
  let L := hits ρ a b x y s cap
  let z := GeneratorCoset.mergeSuccesses L
  have he := hits_exact ρ a b x y s cap hs hc
  have ht : TernaryClosed (⋃ z ∈ L, z.solutions) := he.symm ▸ closed ρ a comm x y
  exact ⟨BudgetTest.shorten D.member z,(BudgetTest.shorten_exact _ D.member_iff _).trans
    ((GeneratorCoset.mergeSuccesses_correct L ht).trans he),
    BudgetTest.shorten_limit _ D.member_iff _⟩

end Stack

end Mixed
end GI.LogSquared.Positions
end

