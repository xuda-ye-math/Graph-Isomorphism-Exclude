module

public import GIReduce.LogSquared.Tables.Summand

@[expose] public section

/-!
# Simultaneous fixation of a vector and a covector

The paired action squares the width of a single step. Its advantage
is that the descent consumes exactly one step per coordinate.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

abbrev Pair (F : Type) (a b : ℕ) := (Space a b → F) × (Space a b → F)

def dual (F : Type) [Field F] (a b : ℕ) :
    RightAction (Special F a b) (Space a b → F) where
  act v g := (g⁻¹).val *ᵥ v
  act_one v := by
    rw [inv_one]
    exact one_mulVec _
  act_mul v g h := by
    rw [_root_.mul_inv_rev,mulVec_mulVec]
    rfl

def both (F : Type) [Field F] (a b : ℕ) :
    RightAction (Special F a b) (Pair F a b) :=
  (vectors SpecialLinearGroup.toGL).prod (dual F a b)

def probe (F : Type) [Field F] (b : ℕ) (i : Fin a) : Pair F a b :=
  (Pi.single (.inl i) 1,Pi.single (.inl i) 1)

theorem probe_iff (g : Special F a b) (i : Fin a) :
    (both F a b).act (probe F b i) g = probe F b i ↔
      ∀ j : Space a b, g.val (.inl i) j = (1 : Matrix (Space a b) (Space a b) F) (.inl i) j ∧
        g.val j (.inl i) = (1 : Matrix (Space a b) (Space a b) F) j (.inl i) := by
  let x : Space a b → F := Pi.single (.inl i) 1
  change (x ᵥ* g.val,(dual F a b).act x g) = (x,x) ↔ _
  rw [Prod.mk.injEq,(dual F a b).act_eq_iff]
  change x ᵥ* g.val = x ∧ ((g⁻¹)⁻¹).val *ᵥ x = x ↔ _
  rw [inv_inv]
  have h : x ᵥ* g.val = x ↔ g.val.row (.inl i) = (1 : Matrix (Space a b) (Space a b) F).row (.inl i) := by
    exact (show x ᵥ* g.val = x ↔ x ᵥ* g.val = x ᵥ* 1 from by rw [vecMul_one]).trans
      (by unfold x; rw [single_one_vecMul,single_one_vecMul])
  have hc : g.val *ᵥ x = x ↔ g.val.col (.inl i) = (1 : Matrix (Space a b) (Space a b) F).col (.inl i) := by
    exact (show g.val *ᵥ x = x ↔ g.val *ᵥ x = 1 *ᵥ x from by rw [one_mulVec]).trans
      (by unfold x; rw [mulVec_single_one,mulVec_single_one])
  rw [h,hc,funext_iff,funext_iff,forall_and]
  rfl

variable [DecidableEq F]

def stop (F : Type) [Field F] [DecidableEq F] (a b : ℕ) :=
  fixed (both F a b) ((List.finRange a).map (probe F b))

theorem stop_range : (stop F a b).group = (pad a).range := by
  ext g
  rw [stop,fixed_iff,pad_iff]
  simp only [List.forall_mem_map,List.mem_finRange,true_implies,probe_iff,pinned]

end GI.LogSquared.Star.Linear
