module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Seek

@[expose] public section

/-!
# The first useful moving test

The successful arm gives the full comparison lifts at every center.
The failing arm reads the complementary support for the smaller jobs.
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
    [∀ i, Finite (V i)] [∀ i, Finite (C i)] [∀ i, Finite (K i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (C i)}

namespace Situated

variable
    {t : ∀ i, Fin (u i) → (f i).K} {l : ∀ i, List ((ρ i).stabilizer (o i))}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {x y : ∀ i, Fin (u i) → V i}
    (h : Situated Γ t l P b c x y) {out : α → Bits}
include h

variable {d : ∀ i, Forest.Display (f i) (Fin 3)}
    (a : DomainWire.Listed Γ d) (rev : Bool)
include a

variable (lower : ∀ i j, (q i).degree ≤ 4 * (d i).parts.n j)

theorem by_selected (j : α → Fin 3)
    (e : ∀ i, Centers.seek (d i).parts (P i)
      (Chart.centered (o i) (t i) (h.reach i)) (o i) (x i) (y i) rev = some (j i))
    (z : Branches Γ (fun i => ordered (f i)) (fun i => labels ((ρ i).stabilizer (o i))) c
      (fun i => selected (Chart.centered (o i) (t i) (h.reach i)) (l i) (h.anchor.top i)
        (P i) (b i) (c i) (x i) (y i) (h.one i) (d i) (lower i) (Centers.index (ρ i) (o i))
        (o i) rev (j i) (e i)) out) :
    Word Γ out := by
  let A := fun i => Chart.centered (o i) (t i) (h.reach i)
  let Q := fun i => Centers.probe (d i).parts (P i) rev (j i)
  let T := fun i => (A i).joint (Q i) (x i) (y i) = Set.univ
  let H := fun i => (ρ i).stabilizer (o i)
  obtain ⟨v,w⟩ := masks a h.routes.degree j (h.located a rev j e)
  have u := original l h.anchor.top h.anchor.degree h.anchor.labels v
  have tests := projectedChecks h.anchor h.routes h.reach x y h.one h.source h.target
    (fun i => Centers.field_kernel (d i).parts (H i) {j i} (B i).σ)
    (fun i => Centers.gens (d i) (H i) (l i) (h.anchor.top i) {j i})
    (fun i => Centers.gens_top (d i) (H i) (l i) (h.anchor.top i) {j i}) u rev
  apply cases_word (P := T) (tests.full h.routes)
  · let g := @Subtype.val α T
    have proper (i : Subtype T) : ∀ z, (Q (g i)).D (x (g i) z) ≠ ⊤ :=
      (A (g i)).proper _ _ _ i.property (i := o (g i))
        (fun m => Centers.found _ _ _ _ _ _ (e (g i)) ⟨i.property,m⟩)
    apply z.proper g _ _ _ (tests.delivered (e := g) (Δ := Γ.reindex g)
      ⟨id,fun _ _ => rfl⟩ (fun i => i.property) proper)
    intro i
    erw [selected,dite_eq_left i.property]
    rfl
  let g := @Subtype.val α (fun i => ¬T i)
  have p (i : {i // ¬T i}) : 0 < n (g i) :=
    positive (A (g i)) (Q (g i)) (x (g i)) (y (g i)) (b (g i)) i.property
  have data := h.reindex g
  have solved := execute_projected (d := fun i => d (g i)) (r := fun i => {j (g i)})
    data.anchor (Word.reindex v g) (Word.reindex w g)
    (fun i => Centers.index (ρ (g i)) (o (g i)))
    (fun i => Centers.size (d (g i)) (j (g i)) (lower (g i) _)) p
    (fun i => x (g i)) (fun i => y (g i)) data.one data.source data.target
    data.routes.budget data.routes.count rev
  apply z.cut g _ (fun i => i.property) _ _ solved
  intro i
  erw [selected,dite_eq_right i.property]

end Situated
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
