module

public import GIReduce.LogSquared.Tables.Permuted
public import GITheory.LogSquared.Models.MatrixCover
public import GIReduce.LogSquared.Tables.Image

@[expose] public section

/-!
# A chain obtained by fixing a matrix basis

Use row vectors in the covering group. Project the chain only after
fixing the basis. This avoids any assumption about which matrices
represent the central kernel, and charges the leaf index in the
quotient rather than the covering group.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open Matrix GI.Tables GI.LogSquared.Models
open scoped MatrixGroups

variable {G T F I : Type} [Group G] [Group T] [Field F] [DecidableEq F]
    [Fintype I] [DecidableEq I] {m n B E d : ℕ}

variable (u : G →* GL I F) (hu : Function.Injective u) (e : Fin m ≃ I)

def vectors : RightAction G (I → F) where
  act v g := v ᵥ* (u g).val
  act_one v := by rw [map_one,Units.val_one,vecMul_one]
  act_mul v g h := by rw [map_mul,Units.val_mul,vecMul_vecMul]

def basisRows (F : Type) [Field F] (e : Fin m ≃ I) : List (I → F) :=
  (List.finRange m).map fun i => Pi.single (e i) (1 : F)

include hu in
theorem basis_fixed : (fixed (vectors u) (basisRows F e)).group = ⊥ := by
  apply bot_unique
  intro g hg
  have h := (fixed_iff _ _ g).mp hg
  rw [Subgroup.mem_bot]
  apply hu
  apply Units.ext
  ext i j
  have hi : Pi.single i (1 : F) ∈ basisRows F e := by
    obtain ⟨a,rfl⟩ := e.surjective i
    exact List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩
  have he : Pi.single i (1 : F) ᵥ* (u g).val = Pi.single i (1 : F) ᵥ* (u 1).val :=
    (h _ hi).trans ((vectors u).act_one _).symm
  rw [single_one_vecMul,single_one_vecMul] at he
  exact congrFun he j

variable [Finite F] [DecidableEq T] (D : Listing T) (A : Listing G)
    (φ : G →* T) (ho : Function.Surjective φ) (τ : RightAction T (Fin n)) (i : Fin n)

def byBasis (hb : Nat.card F ^ m ≤ B) (he : Nat.card T ≤ E) : Refinement τ i B E := by
  have hw : Nat.card (I → F) ≤ B := by
    rw [Nat.card_fun,← Nat.card_congr e,Nat.card_fin]
    exact hb
  let U := fixed (vectors u) (basisRows F e)
  have ht : (U.image A φ).group = ⊥ := by
    change (fixed (vectors u) (basisRows F e)).group.map φ = ⊥
    rw [basis_fixed u hu e,Subgroup.map_bot]
  exact ⟨U.image A φ,projectChain D A φ ho (fixChain A (vectors u) hw (basisRows F e)),
    ht.le.trans bot_le,by rw [ht,Subgroup.index_bot]; exact he⟩

end GI.LogSquared.Star
