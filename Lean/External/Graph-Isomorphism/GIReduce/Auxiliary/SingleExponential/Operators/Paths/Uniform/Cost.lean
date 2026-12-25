module

public import GIReduce.Auxiliary.SingleExponential.Operators.Paths.ScalarTable

@[expose] public section

/-!
# Reading a scalar condition as equality of transported costs

The same source algebra map occurs in both path equations. The twist
terms cancel on the two sides, leaving a direct test on the two costs
at the candidate label. No scalar field enumeration is required.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths.Uniform

open GI.Sift

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {N : Network F G I C} {n : ℕ} (D : N.Guide)

def agrees (v u a b : I) (n : ℕ) (t : Bool) (g : G) : Prop :=
  ∀ (ha : N.Last n v u a) (hb : N.Last n v u b),
    (D.arc (⟨a,ha⟩ : N.Arrival n v u)).cost t g =
      (D.arc (⟨b,hb⟩ : N.Arrival n v u)).cost t g

theorem bad_iff (v u a b : I) (l : List G) :
    BadQuad N D l n v u a b ↔
      ¬(agrees D v u a b n true 1 ∧ ∀ k : Fin l.length,
        agrees D v u a b n false (l.get k) ∧ agrees D v u a b n false (l.get k)⁻¹) := by
  constructor
  · rintro ⟨ha,hb,fail⟩ ⟨target,source⟩
    rcases fail with h | ⟨g,hg,h⟩
    · exact h (target ha hb)
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨k,rfl⟩ := List.get_of_mem hg
      exact h ((source k).1 ha hb)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    obtain ⟨k,rfl⟩ := List.get_of_mem hv
    exact h ((source k).2 ha hb)
  intro h
  by_contra good
  apply h
  refine ⟨fun ha hb => Classical.byContradiction fun he => good ⟨ha,hb,.inl he⟩,fun k => ⟨?_,?_⟩⟩
  · exact fun ha hb => Classical.byContradiction fun he => good
      ⟨ha,hb,.inr ⟨_,List.mem_append_left _ (List.get_mem l k),he⟩⟩
  exact fun ha hb => Classical.byContradiction fun he => good
    ⟨ha,hb,.inr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,List.get_mem l k,rfl⟩),he⟩⟩

theorem agrees_at (op : Network.Guide.OptionPair N n) {J : Type} (e : J ≃ I) (t : Bool) (g : G) :
    agrees D (e (e.symm op.1.1)) (e (e.symm op.1.2)) (e (e.symm op.2.1.val))
      (e (e.symm op.2.2.val)) n t g ↔ (D.arc op.2.1).cost t g = (D.arc op.2.2).cost t g := by
  simp only [Equiv.apply_symm_apply]
  exact ⟨fun h => h op.2.1.property op.2.2.property,fun h _ _ => h⟩

theorem scalar_iff (c : N.Coherent n) (same : ∀ i j, D.Uniform n i j)
    (op op' : Network.Guide.OptionPair N n) (g : G)
    (move : (Network.Guide.optionAction N n).act op g = op') :
    g ∈ scalarTable D op op' ↔ (D.arc op.2.1).cost true g = (D.arc op.2.2).cost true g := by
  subst op'
  rcases op with ⟨⟨i,j⟩,a,b⟩
  let p : N.ρ.act i g = N.ρ.act i g := rfl
  let q : N.ρ.act j g = N.ρ.act j g := rfl
  have h : g ∈ scalarTable D ⟨(i,j),a,b⟩
      ((Network.Guide.optionAction N n).act ⟨(i,j),a,b⟩ g) ↔
      D.srcRatio a b g =
        Arc.unitMap (N.M.pull q) (D.tgtRatio (a.move p q) (b.move p q))⁻¹ :=
    ⟨fun h => h.choose_spec, fun h => ⟨rfl,h⟩⟩
  refine h.trans ?_
  have wa := (D.move c a p q).weight true 1
  have wb := (D.move c b p q).weight true 1
  rw [mul_one,same i j a b] at wa
  rw [mul_one] at wb
  dsimp only [Step.fromMotion] at wa wb
  rw [Network.Guide.srcRatio,Network.Guide.tgtRatio,mul_inv_rev,inv_inv,map_mul,map_inv,
    inv_mul_eq_iff_eq_mul,← mul_assoc,eq_mul_inv_iff_mul_eq]
  exact ⟨fun he => mul_left_cancel (wa.trans ((congrArg (· * _) he).trans wb.symm)),
    fun he => mul_right_cancel (wa.symm.trans ((congrArg (_ * ·) he).trans wb))⟩

end GI.Auxiliary.SingleExponential.Operators.Paths.Uniform
