module

public import GITheory.Auxiliary.SingleExponential.Central.Matrices

@[expose] public section

/-!
# Projective actions with only sign defects

Each class of matrix lifts modulo signs has a representative chosen
using one column in the prime basis. Multiplication and inversion are
ordinary matrix operations followed by this same normalization.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Matrices

open Module Forest GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} {G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (ρ : ProjectiveRight F G V) (one : ∀ x, ρ.act 1 x = x)
    {p n : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V) (i : Fin n)

def value : Q ρ one → (RowEnd F V)ˣ :=
  Quotient.lift (fun x : group ρ one => orient b i (matrix ρ one x)) fun x y h => by
    rcases sign_of_eq ρ one (show q ρ one x = q ρ one y from Quotient.sound h) with e | e
    · rw [e]
    rw [e,orient_neg]

theorem value_mk (x : group ρ one) :
    value ρ one b i (q ρ one x) = orient b i (matrix ρ one x) := rfl

theorem value_one : value ρ one b i 1 = 1 := orient_one b i

theorem valid (z : Q ρ one) : Model.Matches ρ (down ρ one z) (value ρ one b i z) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (μ ρ one) z
  change Model.Matches ρ (label ρ one x) (orient b i (matrix ρ one x))
  rcases orient_cases b i (matrix ρ one x) with e | e
  · rw [e]
    exact x.property
  rw [e]
  obtain ⟨c,hc⟩ : Model.Matches ρ (label ρ one x) (matrix ρ one x) := x.property
  exact ⟨-c,fun v => by rw [push_neg,hc,Units.val_neg,neg_smul]⟩

def chosen (z : Q ρ one) : group ρ one :=
  ⟨(down ρ one z,value ρ one b i z),valid ρ one b i z⟩

theorem recover (z : Q ρ one) : q ρ one (chosen ρ one b i z) = z := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (μ ρ one) z
  exact (eq_of_sign ρ one (x := x) (y := chosen ρ one b i (q ρ one x))
    rfl (orient_cases b i _)).symm

theorem value_mul (z t : Q ρ one) :
    value ρ one b i (z*t) = orient b i (value ρ one b i z * value ρ one b i t) := by
  have h := value_mk ρ one b i (chosen ρ one b i z * chosen ρ one b i t)
  rw [map_mul,recover,recover,map_mul] at h
  exact h

theorem value_inv (z : Q ρ one) :
    value ρ one b i z⁻¹ = orient b i (value ρ one b i z)⁻¹ := by
  have h := value_mk ρ one b i (chosen ρ one b i z)⁻¹
  rw [map_inv,recover,map_inv] at h
  exact h

variable [Finite G] (hs : Series G)

def split : G →* Q ρ one :=
  (unique_section (label ρ one) (onto ρ one) (central ρ one) hs).choose

theorem split_down :
    (down ρ one).comp (split ρ one hs) = MonoidHom.id G :=
  (unique_section (label ρ one) (onto ρ one) (central ρ one) hs).choose_spec.1

def signed : Model.Signed ρ where
  matrix g := value ρ one b i (split ρ one hs g)
  one := by rw [map_one,value_one]
  valid g := by
    have h : down ρ one (split ρ one hs g) = g := DFunLike.congr_fun (split_down ρ one hs) g
    have e := valid ρ one b i (split ρ one hs g)
    rwa [h] at e
  sign g h := by rw [map_mul,value_mul]; exact orient_cases _ _ _

end GI.Auxiliary.SingleExponential.Central.Matrices
