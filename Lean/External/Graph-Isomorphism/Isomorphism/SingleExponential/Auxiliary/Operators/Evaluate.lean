module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Lists
public import GIMachine.Auxiliary.SingleExponential.Central.Problem

@[expose] public section

/-!
# Evaluating an automorphism from generator columns

Attach its prime-field matrix to each generator. The stabilizer chain
uses composition and inverse on those matrices, with the order of
multiplication reversed since the algebra action is on the left.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM
open GI.Position.Batches GI.Faithful

section

variable {p : ℕ} [Fact p.Prime] {G F A : Type} [Group G] [Field F] [Ring A]
    [Algebra (ZMod p) F] [Algebra (ZMod p) A] [Algebra F A] [IsScalarTower (ZMod p) F A]
    (ρ : G →* A ≃ₐ[F] A)

def image (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [Algebra (ZMod p) A]
    [IsScalarTower (ZMod p) F A] (g : G) : RowEnd (ZMod p) A :=
  (rowUnit ((ρ g).toLinearEquiv.restrictScalars (ZMod p))).val

theorem image_one : image ρ p 1 = 1 := by rw [image,map_one]; rfl

theorem image_mul (g t : G) : image ρ p (g*t) = image ρ p t * image ρ p g := by
  apply row_ext
  intro x
  change ρ (g*t) x = ρ g (ρ t x)
  rw [map_mul,AlgEquiv.mul_apply]

theorem image_inv (g : G) : image ρ p g⁻¹ =
    ((rowUnit ((ρ g).toLinearEquiv.restrictScalars (ZMod p)))⁻¹).val := by
  apply row_ext
  intro x
  apply (ρ g).injective
  change ρ g (ρ g⁻¹ x) = ρ g ((ρ g).symm x)
  rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,AlgEquiv.apply_symm_apply]
  rfl

variable {n d : ℕ} [DecidableEq G] (b : Basis (Fin n) (ZMod p) A)
    (u : G →* Perm d) (hu : Function.Injective u)

abbrev model : Evaluate.Model where
  v := Lifts.view u hu
  tag g := vector (rowEndBasis b) (image ρ p g)
  cap := (axes (rowEndBasis b)).tests.length + 1 + (axes (rowEndBasis b)).tests.length * p
  bound g := Coeff.vector_length (axes (rowEndBasis b)).tests (fun c => c (image ρ p g))

end

variable {α : Type} {Γ : Formula.Context α} {p n d : α → ℕ} [∀ i, Fact (p i).Prime]
    {G F A : α → Type} [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]
    (ρ : ∀ i, G i →* A i ≃ₐ[F i] A i)
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (u : ∀ i, G i →* Perm (d i)) (hu : ∀ i, Function.Injective (u i))
    (h : Shown Γ b) (hd : Num Γ d)
include h hd hu

theorem operations [∀ i, DecidableEq (G i)] :
    Evaluate.Operations Γ (fun i => model (ρ i) (b i) (u i) (hu i)) where
  degree := hd
  capacity := (h.endBasis.width.add (Num.const Γ 1)).add (h.endBasis.width.mul h.prime)
  one := h.endRing.one.congr fun i =>
    congrArg (vector (rowEndBasis (b i))) (image_one (ρ i)).symm
  multiply Δ e r hr g t hg ht := by
    have c := h.endRing.weaken (e := e) (Δ := Δ) ⟨r,hr⟩
    exact (c.mul (fun i => image (ρ (e i)) (p (e i)) (t i))
      (fun i => image (ρ (e i)) (p (e i)) (g i)) ht hg).congr
      fun i => congrArg (vector (rowEndBasis (b (e i)))) (image_mul _ _ _).symm
  invert Δ e r hr g hg := by
    have c := h.endRing.weaken (e := e) (Δ := Δ) ⟨r,hr⟩
    exact (inverse c (fun i => rowUnit
      (((ρ (e i)) (g i)).toLinearEquiv.restrictScalars (ZMod (p (e i))))) hg).congr
      fun i => congrArg (vector (rowEndBasis (b (e i)))) (image_inv _ _).symm

theorem evaluate (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (hg : PermList Γ (fun i => (l i).map (u i)))
    (hr : Word Γ (fun i => matrix (rowEndBasis (b i)) ((l i).map (image (ρ i) (p i)))))
    (g : ∀ i, G i) (ht : Scan.Table Γ (fun i => u i (g i))) :
    Map Γ b b (fun i => (ρ i (g i)).toLinearMap.restrictScalars (ZMod (p i))) := by
  classical
  have o := operations ρ u hu h hd
  have tags : Evaluate.Tagged Γ (fun i => model (ρ i) (b i) (u i) (hu i)) l := by
    apply Evaluate.Tagged.make
    · apply Word.congr hg
      intro i
      exact congrArg (Codec.permutation (d i)).list.put
        (congrArg (fun f : G i →* Perm (d i) => (l i).map f) (Lifts.view_act (u i) (hu i)).symm)
    let k := fun i => (l i).length
    exact (h.endBasis.liftFin k).image (fun z => image (ρ z.1) (p z.1))
      (hr.liftFin k) Sigma.snd (Num.finIndex Γ k)
  refine ⟨h,h,h.unpack (fun i => image (ρ i) (p i) (g i))
    (Evaluate.evaluate o tags hl g ?_)⟩
  exact Word.congr ht fun i => congrArg (Codec.permutation (d i)).put
    (DFunLike.congr_fun (Lifts.view_act (u i) (hu i)).symm (g i))

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM
