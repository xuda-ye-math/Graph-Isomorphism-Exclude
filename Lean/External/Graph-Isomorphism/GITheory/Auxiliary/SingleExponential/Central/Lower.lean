module

public import GITheory.Auxiliary.SingleExponential.Central.Encoding
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Lowering the coefficient field of the operators

A generator multiplication enforces linearity over the larger field.
The projection separates the original space and the auxiliary space.
The only relation between the two blocks is the repeated-copy arrow.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Encoding

open Module

variable {F L G Ω W U S : Type} [Field F] [Field L] [Algebra F L] [Group G]
    [AddCommGroup U] [Module L U] [Module F U] [IsScalarTower F L U]
    [AddCommGroup S] [Module F S]

def extra (n : ℕ) (ρ : RightAction G Ω) : RightAction G (Fin n ⊕ Ω) where
  act l g := l.map id fun x => ρ.act x g
  act_one := by rintro (_|_) <;> simp
  act_mul := by rintro (_|_) g k <;> simp [RightAction.act_mul]

variable (ρ : RightAction G Ω) (ops : Ω → End L U) (a : L) (δ : S →ₗ[F] U)

def scale (F U : Type) [Field F] [Algebra F L] [AddCommGroup U] [Module L U]
    [Module F U] [IsScalarTower F L U] (a : L) : End F U :=
  (a • (LinearMap.id : End L U)).restrictScalars F

def lower : Fin 4 ⊕ Ω → End F (S × U)
  | .inl 0 => 1
  | .inl 1 => LinearMap.prodMap LinearMap.id 0
  | .inl 2 => LinearMap.prodMap 0 (scale F U a)
  | .inl 3 => (LinearMap.inr F S U).comp (δ.comp (LinearMap.fst F S U))
  | .inr x => LinearMap.prodMap 0 ((ops x).restrictScalars F)

theorem linear (ha : Algebra.adjoin F ({a} : Set L) = ⊤) (V : End F U)
    (h : ∀ u, V (a • u) = a • V u) :
    ∃ B : End L U, B.restrictScalars F = V := by
  have all (x : L) (hx : x ∈ Algebra.adjoin F ({a} : Set L)) : ∀ u, V (x • u) = x • V u := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact (Set.mem_singleton_iff.mp hx).symm ▸ h
    | algebraMap c =>
      intro u
      rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,map_smul]
    | add x y _ _ hi hj =>
      intro u
      rw [add_smul,add_smul,map_add,hi,hj]
    | mul x y _ _ hi hj =>
      intro u
      rw [mul_smul,mul_smul,hi,hj]
  exact ⟨{
    toFun := V
    map_add' := V.map_add
    map_smul' := fun x u => all x (by rw [ha]; exact Algebra.mem_top) u },rfl⟩

theorem diagonal (V : End F (S × U))
    (h : ∀ s u, V (s,0) = ((V (s,u)).1,0)) :
    ∃ A : End F S, ∃ B : End F U, V = A.prodMap B := by
  refine ⟨(LinearMap.fst F S U).comp (V.comp (LinearMap.inl F S U)),
    (LinearMap.snd F S U).comp (V.comp (LinearMap.inr F S U)),?_⟩
  apply LinearMap.ext
  rintro ⟨s,u⟩
  refine Prod.ext (congrArg Prod.fst (h s u)).symm ?_
  change (V (s,u)).2 = (V (0,u)).2
  have he : (V (s,0)).2 = 0 := congrArg Prod.snd (h s u)
  rw [show (s,u) = (s,0) + (0,u) by simp,map_add,Prod.snd_add,he,zero_add]

theorem satisfy (g : G) (A : End F S) (B : End L U) (h : Intertwines ρ ops g B)
    (he : Over δ A (B.restrictScalars F)) :
    Intertwines (extra 4 ρ) (lower ops a δ) g (A.prodMap (B.restrictScalars F)) := by
  rintro (i|x) ⟨s,u⟩
  · fin_cases i
    · rfl
    · exact Prod.ext rfl (map_zero B)
    · exact Prod.ext (map_zero A) (map_smul B a u)
    exact Prod.ext (map_zero A) (he s)
  exact Prod.ext (map_zero A) (h x u)

theorem factor (ha : Algebra.adjoin F ({a} : Set L) = ⊤)
    {g : G} {V : End F (S × U)} (h : Intertwines (extra 4 ρ) (lower ops a δ) g V) :
    ∃ A : End F S, ∃ B : End L U, V = A.prodMap (B.restrictScalars F) ∧
      Intertwines ρ ops g B ∧ Over δ A (B.restrictScalars F) := by
  obtain ⟨A,B,rfl⟩ := diagonal V (fun s u => h (.inl 1) (s,u))
  obtain ⟨C,rfl⟩ := linear a ha B (fun u => congrArg Prod.snd (h (.inl 2) (0,u)))
  exact ⟨A,C,rfl,fun x u => congrArg Prod.snd (h (.inr x) (0,u)),
    fun s => congrArg Prod.snd (h (.inl 3) (s,0))⟩

end GI.Auxiliary.SingleExponential.Central.Encoding
