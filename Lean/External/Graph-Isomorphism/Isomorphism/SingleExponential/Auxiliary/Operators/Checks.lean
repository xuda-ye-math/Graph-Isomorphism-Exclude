module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Obtain
public import Isomorphism.SingleExponential.Auxiliary.Operators.Routes

@[expose] public section

/-!
# Tests of moving-center prescriptions

Read the source check and the pullback at a specified endpoint
and label. In the full case every lift has a unit value. Its
coordinates and the displayed kernel then give the native leaf.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Moving

open GI.Position.Batches First.Affine.Chart


open GI.Position.BudgetTest Affine.Principal

abbrev pull {K H C : Type} [Field K] [Group H] [Ring C] [Algebra K C]
    (B : Coefficients K H C) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) C] (g : H) :
    C →ₗ[ZMod p] C :=
  ({ __ := B.γ g, commutes' := B.prime p g } : C ≃ₐ[ZMod p] C).toLinearMap

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {G H K C V : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    [∀ i, Field (K i)] [∀ i, Ring (C i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {p m s u : α → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {B : ∀ i, Coefficients (K i) (H i) (C i)} {P : ∀ i, Anchor (B i) (V i)}
    {ρ : ∀ i, RightAction (G i) (Fin (u i))} {A : ∀ i, Chart (ρ i) (H i)}
    {Q : ∀ i, Question (P i)} {x y : ∀ i, Fin (u i) → V i}

structure AtCenters (Γ : Formula.Context α) (π : ∀ i, G i →* Perm (s i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (R : ∀ i, Relaxation (A i) (Q i) (x i) (y i)) : Prop where
  get : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Fin (u (e i)), Num Δ (fun i => (a i).val) →
      Native Δ (fun i => π (e i)) (fun i => c (e i))
        (fun i g => pull (B (e i)) (p (e i)) ((A (e i)).label (a i) g))
        (fun i => ((Q (e i)).D (x (e i) (a i))).restrictScalars (ZMod (p (e i))))
        (fun i => (R (e i)).U (a i)) (fun i => (R (e i)).V (a i))

structure Checks (Γ : Formula.Context α) (π : ∀ i, G i →* Perm (s i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (U : ∀ i a g, (Q i).Reply (x i a) (x i ((ρ i).act a g)) ((A i).label a g))
    (T : ∀ i a, (Q i).Reply (x i a) (y i a) 1) : Prop where
  algebra : Nonunit.Visible Γ c
  kernel : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Fin (u (e i)), Num Δ (fun i => (a i).val) →
      Kernel Δ (fun i => c (e i))
        (fun i => ((Q (e i)).D (x (e i) (a i))).restrictScalars (ZMod (p (e i))))
  target : Indexed Γ (fun i a => unitCode (c i) (T i a).unit)
  source : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Fin (u (e i)), Num Δ (fun i => (a i).val) →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => π (e i) (g i)) →
      Word Δ (fun i => unitCode (c (e i)) (U (e i) (a i) (g i)).unit) ∧
      Map Δ (fun i => c (e i)) (fun i => c (e i))
        (fun i => pull (B (e i)) (p (e i)) ((A (e i)).label (a i) (g i)))

namespace Checks

variable {π : ∀ i, G i →* Perm (s i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {U : ∀ i a g, (Q i).Reply (x i a) (x i ((ρ i).act a g)) ((A i).label a g)}
    {T : ∀ i a, (Q i).Reply (x i a) (y i a) 1}
    (w : Checks Γ π c U T)
include w

theorem delivered {e : β → α} (j : Inclusion Γ Δ e)
    (all : ∀ i, (A (e i)).joint (Q (e i)) (x (e i)) (y (e i)) = Set.univ)
    (proper : ∀ i a, (Q (e i)).D (x (e i) a) ≠ ⊤) :
    AtCenters Δ (fun i => π (e i)) (fun i => c (e i)) (fun i =>
      (A (e i)).relax (Q (e i)) (x (e i)) (y (e i)) (all i) (proper i) (U (e i)) (T (e i))) := by
  constructor
  intro γ Λ f k a ha
  let l : Inclusion Γ Λ (e ∘ f) :=
    ⟨k.port ∘ j.port,fun b i => (k.value (j.port b) i).trans (j.value b _)⟩
  refine ⟨w.algebra.weaken l,w.kernel l a ha,
    value (w.target.get l a ha) _ (fun _ => (Option.some_get _).symm),?_⟩
  intro ε Ξ d z g hg
  have t := w.source (e := e ∘ f ∘ d) (Δ := Ξ)
    ⟨z.port ∘ l.port,fun b i => (z.value (l.port b) i).trans (l.value b _)⟩
    (fun i => a (d i)) (ha.weaken z) g hg
  exact ⟨value t.1 _ (fun _ => (Option.some_get _).symm),t.2⟩

theorem full {l : ∀ i, List (G i)} {t : ∀ i, Fin (u i) → G i}
    (r : Routes Γ π l ρ t) :
    Num Γ (fun i => bit ((A i).joint (Q i) (x i) (y i) = Set.univ)) := by
  let m := fun i => (l i).length
  let k := fun j : Σ i, Fin (m i) => u j.1
  let g := fun j : Σ i, Fin (m i) => (l j.1).get j.2
  have target := passes (fun j : Σ i, Fin (u i) => T j.1 j.2)
    (w.target.get (Δ := Γ.bindFin u) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
      Sigma.snd (Num.finIndex Γ u))
  have hg := Atom.Probe.entries (l := l) (f := fun i => π i) r.gens r.degree
  have source := passes (fun j : Σ i, Fin (k i) => U j.1.1 j.2 (g j.1))
    (w.source (Δ := (Γ.bindFin m).bindFin k) (e := fun j => j.1.1)
      ⟨some ∘ some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex (Γ.bindFin m) k)
      (fun j => g j.1) (Word.liftFin hg k)).1
  let R := fun i (a : G i) j => (A i).label j a ∈
    (Q i).solutions (x i j) (x i ((ρ i).act j a))
  have first := allFin (P := fun i j => 1 ∈ (Q i).solutions (x i j) (y i j)) r.count target
  have last := allFin (P := fun i j => ∀ a, R i ((l i).get j) a)
    (Atom.Probe.count (l := l) (f := fun i => π i) r.gens)
    (allFin (P := fun i => R i.1 (g i)) (r.count.liftFin m) source)
  apply (bit_and first last).congr
  intro i
  apply congrArg bit
  rw [(A i).generated _ _ _ _ (r.top i)]
  exact propext (and_congr_right fun _ => ⟨fun e g hg => by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    exact e j,fun e j => e _ (List.get_mem _ _)⟩)

theorem flat {l : ∀ i, List (G i)} {t : ∀ i, Fin (u i) → G i}
    (r : Routes Γ π l ρ t) (o : ∀ i, Fin (u i)) (ho : Num Γ (fun i => (o i).val)) :
    Num Γ (fun i => bit ((A i).joint (Q i) (x i) (y i) = Set.univ ∧
      (Q i).D (x i (o i)) = ⊤)) := by
  have h := w.kernel (e := fun i => i) ⟨id,fun _ _ => rfl⟩ o ho
  exact bit_and (w.full r) ((Components.topTest _ h).congr fun i =>
    congrArg bit (propext (restricted_top (ZMod (p i)) ((Q i).D (x i (o i))))))

end Checks
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
