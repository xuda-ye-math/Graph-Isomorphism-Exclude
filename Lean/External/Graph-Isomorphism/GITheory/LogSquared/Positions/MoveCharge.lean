module

public import GITheory.LogSquared.Positions.MoveFive

@[expose] public section

/-!
# Additive joint rank and index budgets carried by a kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

/-- Two charges for every joint quotient killing K. Each occurrence
of a simple group contributes separately to both charges. -/
def LayerCharge {G : Type} [Group G] (K : Subgroup G) (a b : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] {T : J → Type} [∀ j, Group (T j)] [∀ j, Finite (T j)]
    [∀ j, IsSimpleGroup (T j)] [∀ j, Group.IsPerfect (T j)]
    (p : G →* ∀ j, T j), Surjective p → K ≤ p.ker →
    Fintype.card J ≤ a ∧ ∑ j, Movement.axisBits T j ≤ b

namespace LayerCharge
open GI.FiniteAlgebra Module RankLayer
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    {K M : Subgroup G} {a b c d : ℕ}

theorem combine {L : Subgroup G} (hK : LayerCharge K a b) (hM : LayerCharge M c d)
    (h : ∀ {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
      (p : G →* T), Surjective p → L ≤ p.ker → K ≤ p.ker ∨ M ≤ p.ker) :
    LayerCharge L (a+c) (b+d) := by
  classical
  intro J _ T _ _ _ _ p hp hl
  let P := fun j => K ≤ (coord p j).ker
  obtain ⟨h₁,h₂⟩ := hK _ (project_surjective hp P) (le_ker fun i => i.property)
  have h₃ (i : {j // ¬ P j}) : M ≤ (coord p i.val).ker :=
    (h (coord p i.val) (coord_surjective hp i.val)
      (fun _ hx => congrFun (MonoidHom.mem_ker.mp (hl hx)) _)).resolve_left i.property
  obtain ⟨h₄,h₅⟩ := hM _ (project_surjective hp (fun j => ¬ P j)) (le_ker h₃)
  constructor
  · have he := Fintype.card_subtype_compl P
    have hn : Fintype.card {x // P x} ≤ a := h₁
    omega
  rw [← Fintype.sum_subtype_add_sum_subtype P (Movement.axisBits T)]
  exact Nat.add_le_add h₂ h₅

theorem intersection [K.Normal] [M.Normal] (hK : LayerCharge K a b) (hM : LayerCharge M c d) :
    LayerCharge (K ⊓ M) (a+c) (b+d) := by
  apply combine hK hM
  intro T _ _ _ _ p hp he
  by_cases h : K ≤ p.ker
  · exact Or.inl h
  right
  apply Simple.kill_of_inf p M K
  · exact ((show (K.map p).Normal from Normal.map inferInstance _ hp).eq_bot_or_eq_top).resolve_left
      (mt (Subgroup.map_eq_bot_iff _).mp h)
  rw [inf_comm]
  exact he

theorem trivial : LayerCharge (⊤ : Subgroup G) a b := by
  intro J _ T _ _ _ _ p hp hk
  have : IsEmpty J := by
    constructor
    intro i
    obtain ⟨t,ht⟩ := exists_ne (1 : T i)
    obtain ⟨x,hx⟩ := coord_surjective hp i t
    exact ht (hx.symm.trans (congrFun (MonoidHom.mem_ker.mp (hk (mem_top x))) i))
  simp

end LayerCharge

end GI.LogSquared.Positions
end

