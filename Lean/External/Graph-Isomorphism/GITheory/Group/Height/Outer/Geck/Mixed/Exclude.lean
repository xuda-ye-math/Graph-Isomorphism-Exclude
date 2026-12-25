module

public import GITheory.Group.Height.Outer.Geck.Mixed.Short

@[expose] public section

/-!
# Excluding a short G₂ direction from a root diamond

Two parallel edges in the short direction would have initial
vertices in the embedded root lattice. Their difference would be
orthogonal to the short root, hence have even long coordinate.
It cannot be another simple root.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing RootPairing.EmbeddedG2 Set

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι]

omit [Finite ι] in
theorem primitive {i j x : ι} (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hij : i ≠ j) (a c : ℤ) (he : P.root j = (2 * a) • P.root x + c • P.root i) :
    False := by
  classical
  let ii : b.support := ⟨i,hi⟩
  let jj : b.support := ⟨j,hj⟩
  have hne : ii ≠ jj := fun e => hij (congrArg Subtype.val e)
  have e : b.toWeightBasisInt jj = (2 * a) • P.rootSpanMem ℤ x + c • b.toWeightBasisInt ii := by
    apply Subtype.ext
    simpa only [Submodule.coe_add,Submodule.coe_smul_of_tower,Base.coe_toWeightBasisInt_apply]
      using he
  have h := congrArg (b.toWeightBasisInt.coord jj) e
  rw [map_add,map_smul,map_smul] at h
  simp [Module.Basis.coord_apply,hne.symm,mul_assoc] at h
  omega

theorem no_short [P.EmbeddedG2] {j k l m n : ι} (hi : short P ∈ b.support)
    (hj : j ∈ b.support) (hij : short P ≠ j)
    (hl : P.root l = P.root k + shortRoot P)
    (hm : P.root m = P.root k - P.root j)
    (hn : P.root n = P.root m + shortRoot P) : False := by
  obtain ⟨hk,hks⟩ := odd_pairing hl
  obtain ⟨h,hms⟩ := odd_pairing hn
  have hj' := short_values (P.root.injective.ne hij.symm) (b.root_ne_neg_of_ne hj hi hij.symm)
  have e : P.pairing m (short P) = P.pairing k (short P) - P.pairing j (short P) := by
    rw [← P.root_coroot'_eq_pairing,hm,map_sub]
    simp
  have hzero : P.pairing j (short P) = 0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hk h hj'
    omega
  have hs : P.root j ∈ Submodule.span ℤ {longRoot P, shortRoot P} := by
    simpa only [hm,sub_sub_cancel] using Submodule.sub_mem _ hks hms
  obtain ⟨a,c,he⟩ := Submodule.mem_span_pair.mp hs
  rw [← P.root_coroot'_eq_pairing,← he] at hzero
  simp [longRoot,shortRoot] at hzero
  have ha : a = 2 * (c-a) := by omega
  exact primitive hi hj hij (c-a) c (by rw [← ha,he])

theorem no_three [P.IsReduced] {i j k l m n : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j)
    (hl : P.root l = P.root k + P.root i)
    (hm : P.root m = P.root k - P.root j)
    (hn : P.root n = P.root m + P.root i) (x : ι) : P.pairingIn ℤ x i ≠ 3 := by
  intro e
  let := EmbeddedG2.ofPairingInThree P x i e
  exact no_short hi hj hij hl hm hn

end GI.Geck.Bruhat.Mixed
