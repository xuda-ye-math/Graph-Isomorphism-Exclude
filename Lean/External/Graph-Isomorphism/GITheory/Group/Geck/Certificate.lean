module

public import GITheory.Group.Geck.Code

@[expose] public section

/-!
# A finite test for the root-count upper bound

The list contains one nonnegative integer for a pair of opposite
roots. Its closure under the reflected labels is a check on integers.
An induction in the actual root datum proves it contains every root
code up to sign. The lists need not be minimal or duplicate-free.
-/

namespace GI.Geck.Code
variable {r : ℕ}

def check (rows : Fin r → ℤ) (s : List ℕ) : Bool :=
  (List.finRange r).all (fun i => s.contains (rows i).natAbs) &&
    s.all fun x => (List.finRange r).all fun i =>
      s.contains ((x:ℤ) - digit x i.val * rows i).natAbs

theorem check_iff (rows : Fin r → ℤ) (s : List ℕ) :
    check rows s = true ↔
    (∀ i, (rows i).natAbs ∈ s) ∧
    (∀ x ∈ s, ∀ i, ((x:ℤ) - digit x i.val * rows i).natAbs ∈ s) := by
  simp [check,List.all_eq_true]

def Certified (A : Matrix (Fin r) (Fin r) ℤ) (n : ℕ) : Prop :=
  ∃ s : List ℕ, 2*s.length ≤ n ∧ check (fun i => pack (A i)) s = true

end GI.Geck.Code

namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {r n : ℕ} (s : Fin r ≃ b.support) [Fintype ι] [P.IsReduced]
open Code

def HasCartan (b : P.Base) (A : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ s : Fin r ≃ b.support, ∀ i j, b.cartanMatrix (s i) (s j) = A i j

private theorem reflects {v : List ℕ} (h : check (fun i => code s (s i)) v = true)
    (j : ι) (hj : (code s j).natAbs ∈ v) (i : Fin r) :
    (code s (P.reflectionPerm (s i) j)).natAbs ∈ v := by
  have ht := ((check_iff _ _).mp h).2 _ hj i
  by_cases hs : 0 ≤ code s j
  · rw [Int.natCast_natAbs,abs_of_nonneg hs] at ht
    rwa [code_reflect]
  · have ht' : (code s (P.reflectionPerm (s i) (P.reflectionPerm j j))).natAbs ∈ v := by
      rw [code_reflect,code_neg]
      rwa [Int.natCast_natAbs,abs_of_neg (by omega : code s j < 0)] at ht
    have he : P.reflectionPerm (s i) (P.reflectionPerm j j) =
        P.reflectionPerm (P.reflectionPerm (s i) j) (P.reflectionPerm (s i) j) := by
      apply P.root.injective
      rw [P.root_reflectionPerm,P.root_reflectionPerm,P.reflection_apply_self,
        P.root_reflectionPerm,P.reflection_apply_self,P.root_reflectionPerm,map_neg]
    rwa [he,code_neg,Int.natAbs_neg] at ht'

theorem codes_mem {v : List ℕ} (h : check (fun i => code s (s i)) v = true)
    (j : ι) : (code s j).natAbs ∈ v := by
  let _ := torsionFree P
  refine b.induction_reflect j (p := fun i => (code s i).natAbs ∈ v) ?_ ?_ ?_
  · intro k hk
    rwa [code_neg,Int.natAbs_neg]
  · intro k hk
    obtain ⟨i,hi⟩ := s.surjective ⟨k,hk⟩
    simpa only [hi] using ((check_iff _ _).mp h).1 i
  · intro k l hk hl
    obtain ⟨i,hi⟩ := s.surjective ⟨l,hl⟩
    simpa only [hi] using reflects s h k hk i

theorem HasCartan.card {A : Matrix (Fin r) (Fin r) ℤ} (h : HasCartan b A)
    (hc : Certified A n) : Nat.card ι ≤ n := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨v,hv,ht⟩ := hc
  have he : (fun i => code s (s i)) = fun i => pack (A i) := by
    funext i
    rw [code_simple]
    simp only [hs]
  rw [← he] at ht
  let f (j : ι) : Bool × v.toFinset :=
    (decide (code s j < 0),⟨(code s j).natAbs,List.mem_toFinset.mpr (codes_mem s ht j)⟩)
  have hf : Function.Injective f := by
    intro j k he
    have ha := congrArg (fun t : Bool × v.toFinset => t.2.val) he
    have hs := congrArg Prod.fst he
    simp only [f,decide_eq_decide] at ha hs
    apply code_injective s
    omega
  have hr := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := ↥v.toFinset),Fintype.card_coe] at hr
  exact hr.trans ((Nat.mul_le_mul_left _ (List.toFinset_card_le v)).trans hv)

omit [Fintype ι] [P.IsReduced] in
theorem HasCartan.rank {A : Matrix (Fin r) (Fin r) ℤ} (h : HasCartan b A) :
    b.support.card = r := by
  obtain ⟨s,_⟩ := h
  simpa using (Fintype.card_congr s).symm

end GI.Geck
