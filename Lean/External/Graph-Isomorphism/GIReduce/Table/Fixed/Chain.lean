module

public import GIReduce.Table.Fixed.Factor

@[expose] public section

/-!
# A fixed lifted series between the image kernel and the whole group

The bottom subgroup is the parameter of the chain. Each link carries
generator lists and a genuine chief step. Structural bounds on the chain
are used only for pricing. Correctness holds without either estimate.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep

variable {H G : Type} [Group H] [Group G] {s d n : ℕ} {B U : Subgroup H}

namespace Factor

variable [B.Normal] [U.Normal]

def orbits (A : Factor s B U) (ρ : RightAction H (Fin n)) : OrbitLayer ρ U :=
  OrbitLayer.build ρ A.upper A.high

/-- The nonabelian section is a power of a simple perfect group. The
multiplicity, rather than its order, is bounded logarithmically. -/
def ShortPower (B U : Subgroup H) [B.Normal] (N : ℕ) : Prop :=
  ∃ (T : Type) (_ : Group T), IsSimpleGroup T ∧ Group.IsPerfect T ∧
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 3 * Nat.clog 2 N ∧ Nonempty (sectionGroup B U ≃* (Fin a → T))

end Factor

inductive Chain (H : Type) [Group H] (s : ℕ) : Subgroup H → Type
  | top : Chain H s ⊤
  | step {B U : Subgroup H} [B.Normal] [U.Normal] (A : Factor s B U)
      (above : Chain H s U) : Chain H s B

namespace Chain

def depth : {B : Subgroup H} → Chain H s B → ℕ
  | _, .top => 0
  | _, @step _ _ _ _ _ _ _ _ tail => tail.depth + 1

open scoped Classical in
noncomputable def sizes : {B : Subgroup H} → Chain H s B → List ℕ
  | _, .top => []
  | _, @step _ _ _ B U _ _ _ tail =>
    if IsMulCommutative (sectionGroup B U) then Nat.card (sectionGroup B U) :: tail.sizes
    else tail.sizes

def narrow (N : ℕ) : {B : Subgroup H} → Chain H s B → Prop
  | _, .top => True
  | _, @step _ _ _ B U _ _ _ tail =>
    (¬ IsMulCommutative (sectionGroup B U) → Factor.ShortPower B U N) ∧ tail.narrow N

variable (c : Chain H s B)

theorem length_bound [Finite H] : Nat.card B * 2 ^ c.depth ≤ Nat.card H := by
  induction c with
  | top => simp only [depth, Nat.pow_zero, Nat.mul_one, Subgroup.card_top, le_refl]
  | step A tail ih =>
    rw [depth, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (Nat.card _)]
    exact le_trans (Nat.mul_le_mul_right _ (subgroup_doubles A.chief.strict)) ih

theorem depth_le {R : Numbered d s G} (S : Scope R H) : c.depth ≤ s ^ 2 := by
  have := S.finite
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact le_trans (Nat.le_mul_of_pos_left _ Nat.card_pos) (c.length_bound.trans S.size)

theorem sizes_lower [Finite H] : ∀ f ∈ c.sizes, 2 ≤ f := by
  induction c with
  | top => exact fun _ h => False.elim (List.not_mem_nil h)
  | @step B U _ _ A tail ih =>
    rw [sizes]
    split
    · rw [List.forall_mem_cons]
      have := (Subgroup.nontrivial_iff_ne_bot _).mpr A.chief.section_minimal.nontrivial
      exact ⟨Finite.one_lt_card, ih⟩
    · exact ih

theorem sizes_pos [Finite H] : 1 ≤ c.sizes.prod :=
  List.prod_pos fun f hf => lt_of_lt_of_le (by decide) (c.sizes_lower f hf)

theorem price [Finite H] {N : ℕ} (hm : c.sizes.prod ≤ N ^ 4) :
    coefficient c.sizes ≤ N ^ 16 := visit_budget c.sizes_lower hm

end Chain

end GI.Tables.Fixed
