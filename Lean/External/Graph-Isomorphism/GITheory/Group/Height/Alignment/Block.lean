module

public import GITheory.Group.Height.Alignment.Absence

@[expose] public section

/-!
# The two projections associated with a row

A marked row records its supported product. An unmarked row uses the
trivial subgroup, so its residual projection is the full row. The extra
trivial main projection does not change any selected class.
-/

namespace GI.Height.Alignment

open Function Subgroup

structure Block (A : Type) [Group A] where
  W : Subgroup A
  normal : W.Normal
  centerless : center W = ⊥
  minimal : W ≠ ⊥ → MinimalNormal W

attribute [instance] Block.normal

namespace Block

variable {A : Type} [Group A] (b : Block A)

def blank (A : Type) [Group A] : Block A where
  W := ⊥
  normal := inferInstance
  centerless := Subsingleton.elim _ _
  minimal h := (h rfl).elim

theorem perfect : Group.IsPerfect b.W := by
  apply Subgroup.isPerfect_iff.mpr
  by_cases h : b.W = ⊥
  · exact le_antisymm (commutator_le_inf _ _ |>.trans inf_le_left) (h.le.trans bot_le)
  apply ((b.minimal h).minimal _ inferInstance
    (commutator_le_inf b.W b.W |>.trans inf_le_left)).resolve_left
  intro he
  apply h
  apply bot_unique
  intro x hx
  have hm : (⟨x,hx⟩ : b.W) ∈ center b.W :=
    mem_center_iff.mpr fun y => Subtype.ext
      (mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp he hx) _ y.property)
  rw [b.centerless,mem_bot] at hm
  exact mem_bot.mpr (congrArg Subtype.val hm)

theorem inner_perfect : Group.IsPerfect (innerImage b.W) := by
  have := b.perfect
  exact Group.IsPerfect.map (mainMap b.W)

theorem major (N : Subgroup (Main b.W)) (hn : N.Normal) (he : N ≠ ⊥) :
    innerImage b.W ≤ N := by
  by_cases h : b.W = ⊥
  · rintro _ ⟨x,hx,rfl⟩
    rw [show x = 1 from mem_bot.mp (h.le hx),map_one]
    exact N.one_mem
  exact inner_le (b.minimal h) N he

variable [Finite A]

structure Cost (b : Block A) (Φ : ℝ) : Prop where
  remainder : Nontrivial (A ⧸ b.W) → potential (A ⧸ b.W) + 1/32 ≤ Φ
  height : b.W ≠ ⊥ → GI.Height.height A ≤ GI.Height.height (Main b.W)
  ratio : b.W ≠ ⊥ → 512 * mass A ≤ 513 * mass (Main b.W)

theorem blank_cost {Φ : ℝ} (h : Nontrivial A → potential A + 1/32 ≤ Φ) :
    (blank A).Cost Φ := by
  refine ⟨?_,fun h => (h rfl).elim,fun h => (h rfl).elim⟩
  intro hn
  let e : A ⧸ (blank A).W ≃* A := QuotientGroup.quotientBot
  rw [potential.congr e]
  exact h e.injective.nontrivial

variable {Φ : ℝ}

theorem Cost.transfer {b : Block A} (h : b.Cost Φ) (hn : Nontrivial A)
    (hp : Nontrivial (Main b.W) → potential (Main b.W) + 1/32 ≤ Φ) :
    potential A + 1/64 ≤ Φ := by
  by_cases hw : b.W = ⊥
  · let e : A ⧸ b.W ≃* A :=
      (QuotientGroup.quotientMulEquivOfEq hw).trans QuotientGroup.quotientBot
    have hh := h.remainder e.symm.injective.nontrivial
    rw [potential.congr e] at hh
    linarith
  have : Nontrivial b.W := b.W.nontrivial_iff_ne_bot.mpr hw
  exact unselected hn (h.height hw) (h.ratio hw) (hp (inner_injective b.centerless).nontrivial)

end Block

namespace Independent

variable {P T I H : Type} [Group P] [Finite P] [Group T] [Finite I] [Group H] [Finite H]
    {F A : Subgroup P} {t s j : ℕ} {p : I → F →* T}
    {e : T ≃* alternatingGroup (Fin t)} {hw : residual j A ≤ F.comap A.subtype}
    {u : I → Finset (Fin t)} (b : Independent p e hw s u)

def block : Block A where
  W := residual j A
  normal := inferInstance
  centerless := b.centerless
  minimal _ := by
    have : Nonempty I := Nat.card_pos_iff.mp (show 0 < Nat.card I by
      by_contra! hn
      have hh := b.main_upper
      rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hh
      exact b.main_positive.not_ge hh) |>.1
    exact b.minimal

theorem block_cost (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (hj : j+1 ≤ height H) (hm : mass A ≤ mass H) {Φ : ℝ} (hΦ : potential H ≤ Φ) :
    b.block.Cost Φ := by
  refine ⟨?_,fun _ => b.full_height.le,fun _ => ?_⟩
  · intro hn
    have hh := quotient_drop (residual j A) le_rfl hn hj hm hΦ
    change potential (A ⧸ residual j A) + 1/32 ≤ Φ
    linarith
  change 512 * mass A ≤ 513 * mass (Main (residual j A))
  have := b.ratio ht hII
  omega

end Independent

end GI.Height.Alignment
