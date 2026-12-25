module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.WordImage
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Descent
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent

@[expose] public section

/-!
# Reading the local projective image by matrix equality

The list of words comes from a capped transversal. A matrix comparison
on the endomorphism algebra tests a kernel element. The same list gives
a lift for each quotient element, including the identity.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module GI.FiniteAlgebra

namespace WordImage

variable {G L : Type} [Group G] [Group L] (f : G →* L)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ f.ker) (s : List G) (cap : ℕ)

def lift (x : G ⧸ f.ker) : G :=
  letI := dec f test ok
  ((representatives f test ok s cap).find? fun g =>
    decide (QuotientGroup.mk' f.ker g = x)).getD 1

theorem lift_right [Finite G] (hs : listGroup s = ⊤) (hi : Nat.card f.range ≤ cap) :
    Function.RightInverse (lift f test ok s cap) (QuotientGroup.mk' f.ker) := by
  let := dec f test ok
  intro x
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (full f test ok s cap hs hi x)
  unfold lift
  cases h : (representatives f test ok s cap).find? (fun g =>
      decide (QuotientGroup.mk' f.ker g = x)) with
  | none => exact (List.find?_eq_none.mp h r hr (decide_eq_true he)).elim
  | some a =>
    have ha := List.find?_some h
    exact of_decide_eq_true ha

end WordImage

namespace ProjectiveImage

variable {G F V : Type} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (σ : ProjectiveRight F G V) {n : ℕ} (b : Basis (Fin n) F (End F V))

abbrev image := σ.conjugation.left

abbrev Local := G ⧸ (image σ).ker

abbrev read : G →* Local σ := QuotientGroup.mk' (image σ).ker

theorem kernel : Normalized.ScalarKernel σ (read σ) := by
  intro g hg
  exact (ChiefSection.in_kernel_iff σ g).mp ((QuotientGroup.eq_one_iff _).mp hg)

variable [DecidableEq F]

def test (g : G) : Bool :=
  decide (LinearMap.toMatrix b b ((image σ g).toLinearMap) =
    LinearMap.toMatrix b b LinearMap.id)

theorem test_eq (g : G) : test σ b g = true ↔ g ∈ (image σ).ker := by
  rw [test,decide_eq_true_eq,(LinearMap.toMatrix b b).injective.eq_iff,MonoidHom.mem_ker]
  exact ⟨fun h => LinearEquiv.ext (LinearMap.congr_fun h),fun h => by rw [h]; rfl⟩

def dec : DecidableEq (Local σ) := WordImage.dec _ (test σ b) (test_eq σ b)

variable [Finite G] (s : List G) (hs : listGroup s = ⊤) (cap : ℕ)
    (hi : Nat.card (image σ).range ≤ cap)

def action : Normalized F (Local σ) V :=
  letI := dec σ b
  Normalized.quotient σ (read σ) (WordImage.lift _ (test σ b) (test_eq σ b) s cap)
    (WordImage.lift_right _ _ _ _ _ hs hi) (kernel σ)

theorem action_factor (g : G) :
    ∃ c : Fˣ, ∀ v, σ.act g v = (c : F) • (action σ b s hs cap hi).act (read σ g) v := by
  let := dec σ b
  obtain ⟨c,hc⟩ := Normalized.quotient_factor σ (read σ)
    (WordImage.lift _ (test σ b) (test_eq σ b) s cap)
    (WordImage.lift_right _ _ _ _ _ hs hi) (kernel σ) g
  refine ⟨c⁻¹,fun v => ?_⟩
  unfold action
  rw [hc,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end ProjectiveImage
end GI.Vector.Coordinates
