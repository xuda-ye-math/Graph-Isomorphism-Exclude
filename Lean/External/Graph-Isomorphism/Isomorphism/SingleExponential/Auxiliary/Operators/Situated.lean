module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Branches

@[expose] public section

/-!
# A transitive system on a normalized group

The original generators act on the letters and the center indices.
One chosen stabilizer carries the prime action matrices. The direct
case needs no recursion once the vector orbit bound is available.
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

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {u : α → ℕ} {ρ : ∀ i, RightAction (f i).K (Fin (u i))} {o : ∀ i, Fin (u i)}
variable {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (C i)}

structure Situated (Γ : Formula.Context α)
    (t : ∀ i, Fin (u i) → (f i).K) (l : ∀ i, List ((ρ i).stabilizer (o i)))
    (P : ∀ i, Anchor (B i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (x y : ∀ i, Fin (u i) → V i) : Prop where
  routes : Routes Γ (fun i => ordered (f i)) (fun i => (f i).localList) ρ t
  base : Num Γ (fun i => (o i).val)
  reach : ∀ i j, (ρ i).act (o i) (t i j) = j
  anchor : Presented Γ P b c (fun i => labels ((ρ i).stabilizer (o i))) l
  source : Indexed Γ (fun i j => vector (b i) (x i j))
  target : Indexed Γ (fun i j => vector (b i) (y i j))
  one : ∀ i j, (P i).read (x i j) = 1
  two : ∀ i j, (P i).read (y i j) = 1

namespace Situated

variable
    {t : ∀ i, Fin (u i) → (f i).K} {l : ∀ i, List ((ρ i).stabilizer (o i))}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {x y : ∀ i, Fin (u i) → V i}
    (h : Situated Γ t l P b c x y) {out : α → Bits}
include h

theorem weaken {e : β → α} (j : Inclusion Γ Δ e) :
    Situated Δ (fun i => t (e i)) (fun i => l (e i)) (fun i => P (e i))
      (fun i => b (e i)) (fun i => c (e i)) (fun i => x (e i)) (fun i => y (e i)) :=
  ⟨h.routes.weaken j,h.base.weaken j,fun i => h.reach (e i),h.anchor.weaken j,
    h.source.weaken j,h.target.weaken j,fun i => h.one (e i),fun i => h.two (e i)⟩

theorem reindex (e : β → α) :
    Situated (Γ.reindex e) (fun i => t (e i)) (fun i => l (e i)) (fun i => P (e i))
      (fun i => b (e i)) (fun i => c (e i)) (fun i => x (e i)) (fun i => y (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

variable [∀ i, Finite (V i)] [∀ i, Finite (C i)]

theorem by_direct (proper : ∀ i, ∃ j, (P i).centralizer (x i j) ≠ ⊤)
    (bound : ∀ i j, ((P i).ρ.action.stabilizer (x i j)).index ≤ limit (q i).degree (u i))
    (z : Branches Γ (fun i => ordered (f i)) (fun i => labels ((ρ i).stabilizer (o i))) c
      (fun i => direct (Chart.centered (o i) (t i) (h.reach i)) (l i) (h.anchor.top i)
        (P i) (b i) (c i) (x i) (y i) (h.one i) (h.two i) (proper i) (bound i)) out) :
    Word Γ out := by
  let A := fun i => Chart.centered (o i) (t i) (h.reach i)
  let T := fun i => (A i).joint (P i).exactTest (x i) (y i) = Set.univ
  have checks := exactChecks h.anchor h.routes h.reach x y h.one h.two h.source h.target
  apply cases_word (P := T) (checks.full h.routes)
  · let e := @Subtype.val α T
    have v (i : Subtype T) : ∀ j, (P (e i)).exactTest.D (x (e i) j) ≠ ⊤ := by
      obtain ⟨j,u⟩ := proper (e i)
      exact (A (e i)).proper _ _ _ i.property (i := j) u
    apply z.proper e _ _ _ (checks.delivered (e := e) (Δ := Γ.reindex e)
      ⟨id,fun _ _ => rfl⟩ (fun i => i.property) v)
    intro i
    erw [direct,dite_eq_left i.property]
  let e := @Subtype.val α (fun i => ¬T i)
  have w := execute_direct h.anchor x y h.one h.two h.source h.target
    h.routes.budget h.routes.count bound
  apply z.cut e _ (fun i => i.property) _ _ (w.weaken (e := e) (Δ := Γ.reindex e)
    ⟨id,fun _ _ => rfl⟩)
  intro i
  erw [direct,dite_eq_right i.property]

end Situated
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
