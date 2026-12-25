module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Decomposition

@[expose] public section

/-!
# Projective fourth powers and line bases

The fourth power of a projective lift has the fourth power of its
scalar defect. A basis that is permuted up to units gives an honest
action on its indices, even when the identity lift is not normalized.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F G U : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]

def projectivePair (ρ : ProjectiveRight F G U) : ProjectiveRight F G (U ⊗[F] U) where
  act g := TensorProduct.congr (ρ.act g) (ρ.act g)
  act_mul g h := by
    obtain ⟨c,hc⟩ := ρ.act_mul g h
    refine ⟨c^2,fun z => ?_⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,smul_add]
    | tmul x y =>
      rw [TensorProduct.congr_tmul,TensorProduct.congr_tmul,TensorProduct.congr_tmul,
        hc,hc,TensorProduct.smul_tmul_smul,sq,Units.val_mul]

def projectiveFour (ρ : ProjectiveRight F G U) :
    ProjectiveRight F G (FourthPower.Space F U) :=
  projectivePair (projectivePair ρ)

theorem projectiveFour_act (ρ : ProjectiveRight F G U) (g : G) :
    (projectiveFour ρ).act g = fourth F (ρ.act g) := rfl

structure LineBasis (ρ : ProjectiveRight F G U) where
  I : Type
  [finite : Fintype I]
  b : Basis I F U
  moves : ∀ g i, ∃ (j : I) (c : Fˣ), ρ.act g (b i) = (c : F) • b j

attribute [instance] LineBasis.finite

namespace LineBasis

variable {ρ : ProjectiveRight F G U} (A : LineBasis ρ)

def index (i : A.I) (g : G) := Classical.choose (A.moves g i)

theorem moves_index (i : A.I) (g : G) :
    ∃ c : Fˣ, ρ.act g (A.b i) = (c : F) • A.b (A.index i g) :=
  Classical.choose_spec (A.moves g i)

theorem unique {i j : A.I} (a b : Fˣ)
    (h : (a : F) • A.b i = (b : F) • A.b j) : i = j := by
  classical
  by_contra hn
  have e := congrArg (A.b.coord i) h
  simp [Basis.coord_apply,Ne.symm hn] at e

def labels : RightAction G A.I where
  act := A.index
  act_one i := by
    obtain ⟨c,hc⟩ := ρ.act_mul 1 1
    obtain ⟨a,ha⟩ := A.moves_index i 1
    rw [one_mul] at hc
    have he : A.b i = (c : F) • ρ.act 1 (A.b i) :=
      (ρ.act 1).injective (by rw [map_smul]; exact hc _)
    apply A.unique (c*a) 1
    rw [Units.val_one,one_smul,Units.val_mul,mul_smul,← ha,← he]
  act_mul i g h := by
    obtain ⟨a,ha⟩ := A.moves_index i g
    obtain ⟨b,hb⟩ := A.moves_index (A.index i g) h
    obtain ⟨c,hc⟩ := ρ.act_mul g h
    obtain ⟨d,hd⟩ := A.moves_index i (g*h)
    apply A.unique d (c*(a*b))
    rw [← hd,hc,ha,map_smul,hb,Units.val_mul,Units.val_mul,mul_smul,mul_smul]

theorem moves_label (i : A.I) (g : G) :
    ∃ c : Fˣ, ρ.act g (A.b i) = (c : F) • A.b (A.labels.act i g) :=
  A.moves_index i g

end LineBasis
end GI.Vector.Coordinates
