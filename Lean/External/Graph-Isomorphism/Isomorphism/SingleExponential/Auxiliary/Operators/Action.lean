module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Lists
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring
public import GIMachine.Auxiliary.SingleExponential.Central.Problem
public import GITheory.Auxiliary.SingleExponential.Operators.PrimeAction

@[expose] public section

/-!
# Evaluating a genuine matrix action

The permutation sift only needs multiplication and inversion of
the corresponding units. The basis may be for a row algebra on
prime coordinates, including a semilinear action over an extension.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM GI.Faithful
open GI.Position.Batches

section

variable {n p d : ℕ} [Fact p.Prime] {G A : Type} [Group G] [DecidableEq G]
    [Ring A] [Algebra (ZMod p) A]
    (u : G →* Perm d) (hu : Function.Injective u)
    (b : Basis (Fin n) (ZMod p) A) (ρ : G →* Aˣ)

abbrev model : Evaluate.Model where
  v := Lifts.view u hu
  tag g := vector b (ρ g).val
  cap := (axes b).tests.length + 1 + (axes b).tests.length * p
  bound g := Coeff.vector_length (axes b).tests (fun c => c (ρ g).val)

end

variable {α : Type} {Γ : Formula.Context α} {p n d : α → ℕ} [∀ i, Fact (p i).Prime]
    {G A : α → Type} [∀ i, Group (G i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (A i)]
    (u : ∀ i, G i →* Perm (d i)) (hu : ∀ i, Function.Injective (u i))
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (ρ : ∀ i, G i →* (A i)ˣ)
    (h : Nonunit.Visible Γ b) (hd : Num Γ d)
include hu h hd

theorem operations [∀ i, DecidableEq (G i)] :
    Evaluate.Operations Γ (fun i => model (u i) (hu i) (b i) (ρ i)) where
  degree := hd
  capacity := (h.width.add (Num.const Γ 1)).add (h.width.mul h.prime)
  one := h.one.congr fun i => by
    change _ = vector (b i) ((ρ i) 1).val
    rw [map_one,Units.val_one]
  multiply Δ e r hr g t hg ht := by
    have c := h.weaken (e := e) (Δ := Δ) ⟨r,hr⟩
    refine (c.mul (fun i => (ρ (e i) (g i)).val) (fun i => (ρ (e i) (t i)).val)
      hg ht).congr fun i => ?_
    exact congrArg (vector (b (e i))) (congrArg Units.val (map_mul (ρ (e i)) _ _).symm)
  invert Δ e r hr g hg := by
    have c := h.weaken (e := e) (Δ := Δ) ⟨r,hr⟩
    refine (BasisRAM.inverse c (fun i => ρ (e i) (g i)) hg).congr fun i => ?_
    exact congrArg (vector (b (e i))) (congrArg Units.val (map_inv (ρ (e i)) _).symm)

theorem evaluate (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (hg : PermList Γ (fun i => (l i).map (u i)))
    (hr : Word Γ (fun i => matrix (b i) ((l i).map fun g => (ρ i g).val)))
    (g : ∀ i, G i) (ht : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => vector (b i) (ρ i (g i)).val) := by
  classical
  have o := operations u hu ρ h hd
  have tags : Evaluate.Tagged Γ (fun i => model (u i) (hu i) (b i) (ρ i)) l := by
    apply Evaluate.Tagged.make
    · apply Word.congr hg
      intro i
      exact congrArg (Codec.permutation (d i)).list.put
        (congrArg (fun f : G i →* Perm (d i) => (l i).map f) (Lifts.view_act (u i) (hu i)).symm)
    let t := fun i => (l i).length
    have s : Shown Γ b := ⟨h.prime,h.size⟩
    exact (s.liftFin t).image (fun z g => (ρ z.1 g).val) (hr.liftFin t)
      Sigma.snd (Num.finIndex Γ t)
  refine Evaluate.evaluate o tags hl g ?_
  exact Word.congr ht fun i => congrArg (Codec.permutation (d i)).put
    (DFunLike.congr_fun (Lifts.view_act (u i) (hu i)).symm (g i))

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
