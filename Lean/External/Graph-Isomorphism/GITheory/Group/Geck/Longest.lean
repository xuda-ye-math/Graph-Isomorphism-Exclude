module

public import GITheory.Group.Geck.Long

@[expose] public section

/-!
# Every nonempty reduced integral datum has a long simple root

The positive invariant form takes its maximal root length on the
base. The strict Coxeter-weight inequality bounds the pairing with
a maximal-length root away from the opposite pair.
-/

namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι]

omit [Fintype ι] in
theorem torsionFree (P : RootPairing ι ℤ M N) : Module.IsTorsionFree ℤ M :=
  Function.Injective.moduleIsTorsionFree P.toPerfPair P.toPerfPair.injective
    (map_smul P.toPerfPair)

noncomputable def norm (P : RootPairing ι ℤ M N) (i : ι) : ℤ :=
  (P.posRootForm ℤ).form (P.root i) (P.root i)

theorem norm_pos (P : RootPairing ι ℤ M N) (i : ι) : 0 < norm P i := by
  obtain ⟨s,hs,he⟩ := (P.posRootForm ℤ).exists_pos_eq i
  unfold norm
  rw [← he]
  exact hs

theorem norm_reflect (P : RootPairing ι ℤ M N) (i j : ι) :
    norm P (P.reflectionPerm i j) = norm P j := by
  unfold norm
  rw [P.root_reflectionPerm]
  exact (P.posRootForm ℤ).isOrthogonal_reflection i _ _

variable [P.IsReduced]

theorem maximal_long {i : ι} (h : ∀ j, norm P j ≤ norm P i) : Long P i := by
  let _ := torsionFree P
  intro j hj hm
  have hw : P.pairing j i * P.pairing i j < 4 := by
    have he : P.root j ≠ -P.root i := by
      intro he
      apply hm
      apply P.root.injective
      rw [he,P.root_reflectionPerm,P.reflection_apply_self]
    have he' : P.coxeterWeightIn ℤ j i < 4 :=
      lt_of_le_of_ne (P.coxeterWeightIn_le_four ℤ j i) (P.coxeterWeightIn_ne_four ℤ hj he)
    have hh : P.coxeterWeightIn ℤ j i = P.coxeterWeight j i := P.algebraMap_coxeterWeightIn ℤ j i
    rw [hh] at he'
    exact he'
  have hb : P.pairing j i * norm P i = P.pairing i j * norm P j :=
    (P.posRootForm ℤ).toInvariantForm.pairing_mul_eq_pairing_mul_swap _ _
  have hx : P.pairing j i ^ 2 < 4 := by
    apply lt_of_mul_lt_mul_right _ (norm_pos P j).le
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h j) (sq_nonneg _)) ?_
    rw [pow_two,mul_assoc,hb,← mul_assoc]
    exact mul_lt_mul_of_pos_right hw (norm_pos P j)
  constructor <;> nlinarith

theorem long_simple [Nonempty ι] (b : P.Base) : ∃ i : b.support, Long P i := by
  let _ := torsionFree P
  obtain ⟨i,hi,hm⟩ := b.support.exists_max_image (norm P) b.support_nonempty
  refine ⟨⟨i,hi⟩,maximal_long (fun j => ?_)⟩
  exact b.induction_reflect j (p := fun k => norm P k ≤ norm P i)
    (fun _ h => by rw [norm_reflect]; exact h) hm
    (fun _ _ h _ => by rw [norm_reflect]; exact h)

end GI.Geck
