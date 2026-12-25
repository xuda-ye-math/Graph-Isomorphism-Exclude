module

public import GITheory.Group.Blocks.Width
public import GITheory.Group.Primitive.Restricted

@[expose] public section

/-!
# The order cost of one level

The kernel of the current level acts independently on the children
only as an upper bound. Its actual map into the product has kernel
contained in the next level's kernel. No independence or lifting
assumption on those component actions is required.
-/

namespace GI.Service.Partition

open RightAction.Primitive

variable {G X : Type} [Group G] {D : Domain G X}
    (P Q : Partition D)

abbrev K := P.action.toPerm.ker

abbrev Child (x : X) := (P.internal x).onBlocks _ (P.trace_invariant Q x)

theorem kernel_fixes (x : X) : P.K ≤ P.fixer x :=
  fun g hg => (P.action.ker_iff_fixed g).mp hg (Quotient.mk P.r x)

def childMap (x : X) : P.K →* (P.Child Q x).toPerm.range :=
  (P.Child Q x).toPerm.rangeRestrict.comp (Subgroup.inclusion (P.kernel_fixes x))

theorem childMap_fixed (x : X) (g : P.K) (h : P.childMap Q x g = 1) (y : P.Block x) :
    Q.r (D.ρ.act y.val g.val) y.val := by
  have he : Subgroup.inclusion (P.kernel_fixes x) g ∈ (P.Child Q x).toPerm.ker :=
    MonoidHom.mem_ker.mpr (congrArg Subtype.val h)
  exact (RightAction.block_kernel (P.trace_invariant Q x) _).mp he y

variable [Fintype X]

noncomputable def joint : P.K →* ∀ a : P.Active, (P.Child Q a.val.out).toPerm.range :=
  MonoidHom.pi fun a => P.childMap Q a.val.out

variable {P Q} (h : P.MaximalLevel Q)

include h in
theorem joint_kernel (g : P.K) (hg : g ∈ (P.joint Q).ker) : g.val ∈ Q.K := by
  apply (RightAction.block_kernel Q.invariant _).mpr
  intro x
  by_cases hx : P.Large x
  · let a : Quotient P.r := Quotient.mk P.r x
    have ha : P.r x a.out := P.r.symm (Quotient.mk_out x)
    have hl : P.Large a.out := by unfold Large; rw [← P.width_eq ha]; exact hx
    have he := congrFun (MonoidHom.mem_ker.mp hg) ⟨a,hl⟩
    exact P.childMap_fixed Q a.out g he ⟨x,ha⟩
  exact h.small hx ((RightAction.block_kernel P.invariant _).mp g.property x)

def levelBudget (d n : ℕ) := (2 * (normBudget d n)^2) * Nat.sqrt n

variable {d : ℕ} (hc : GammaHat d G) (ho : P.InsideOrbits)

include h hc ho

theorem joint_range :
    Nat.card (P.joint Q).range ≤ 2 ^ levelBudget d (Fintype.card X) := by
  classical
  let := Fintype.ofFinite P.Active
  have hl (a : P.Active) : Nat.card (P.Child Q a.val.out).toPerm.range ≤
      2 ^ (2 * (normBudget d (Fintype.card X))^2) := by
    apply (h.primitive ho a.property).restricted_order (hc.subgroup _)
    refine (h.children a.property).card.2.trans ?_
    rw [Nat.card_eq_fintype_card]
    exact P.width_le _
  refine ((P.joint Q).range.card_le_card_group).trans ?_
  rw [Nat.card_pi]
  refine (Finset.prod_le_prod (fun a _ => hl a)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,levelBudget,pow_mul 2 _ (Nat.sqrt _)]
  apply Nat.pow_le_pow_right (by positivity)
  simpa only [Nat.card_eq_fintype_card] using P.active_size

theorem level_order :
    Nat.card (G ⧸ Q.K) ≤ Nat.card (G ⧸ P.K) * 2 ^ levelBudget d (Fintype.card X) := by
  have := hc.1
  let f := P.joint Q
  have hk : Nat.card f.ker ≤ Nat.card Q.K :=
    Nat.card_le_card_of_injective (fun g : f.ker => ⟨g.val.val,joint_kernel h _ g.property⟩)
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : Q.K => z.val) e)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := Q.K))
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup Q.K,
    Subgroup.card_eq_card_quotient_mul_card_subgroup P.K,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact Nat.mul_le_mul (joint_range h hc ho) hk

end GI.Service.Partition
