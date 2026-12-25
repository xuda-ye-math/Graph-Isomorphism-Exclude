module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Moving

@[expose] public section

/-!
# Observing the two outcomes of the moving-center procedure

The procedure computes an arbitrary output word by callbacks. The
same property after extending the input context exposes the branch
bit and every requested word on a known branch.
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


section Tag

variable {G H K C V : Type} [Group G] [Group H] [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V] {u s n p : ℕ}
    {B : Coefficients K H C} {P : Anchor B V} {ρ : RightAction G (Fin u)}
    {A : Chart ρ H} {x y : Fin u → V}

def Outcome.IsProper : Outcome A P x y s n p → Prop
  | .proper _ _ => True
  | .cut _ _ _ => False

end Tag

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {G H K C V : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    [∀ i, Field (K i)] [∀ i, Ring (C i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {p n m s u : α → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {B : ∀ i, Coefficients (K i) (H i) (C i)} {P : ∀ i, Anchor (B i) (V i)}
    {ρ : ∀ i, RightAction (G i) (Fin (u i))} {A : ∀ i, Chart (ρ i) (H i)}
    {x y : ∀ i, Fin (u i) → V i}


structure Observed (Γ : Formula.Context α) (π : ∀ i, G i →* Perm (s i))
    (v : ∀ i, H i →* Perm (s i)) (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (z : ∀ i, Outcome (A i) (P i) (x i) (y i) (s i) (n i) (p i)) : Prop where
  algebra : Nonunit.Visible Γ c
  word : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ {out : β → Bits}, Branches Δ (fun i => π (e i)) (fun i => v (e i)) (fun i => c (e i))
      (fun i => z (e i)) out → Word Δ out

namespace Observed

variable {π : ∀ i, G i →* Perm (s i)} {v : ∀ i, H i →* Perm (s i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {z : ∀ i, Outcome (A i) (P i) (x i) (y i) (s i) (n i) (p i)}
    (h : Observed Γ π v c z)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Observed Δ (fun i => π (e i)) (fun i => v (e i)) (fun i => c (e i)) (fun i => z (e i)) :=
  ⟨h.algebra.weaken f,fun g => h.word (e := e ∘ _) ⟨g.port ∘ f.port,
    fun k i => (g.value (f.port k) i).trans (f.value k _)⟩⟩

theorem reindex (e : β → α) :
    Observed (Γ.reindex e) (fun i => π (e i)) (fun i => v (e i))
      (fun i => c (e i)) (fun i => z (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem tag : Num Γ (fun i => bit (z i).IsProper) := by
  apply h.word (e := id) ⟨id,fun _ _ => rfl⟩
  constructor
  · intro β e Q R eq _
    apply (Num.const _ 1).congr
    intro i
    have b : (z (id (e i))).IsProper := by rw [eq i]; exact True.intro
    exact (bit_true b).symm
  intro β e Q strict W eq _
  apply (Num.const _ 0).congr
  intro i
  have b : ¬(z (id (e i))).IsProper := by rw [eq i]; exact not_false
  exact (bit_false b).symm

variable (Q : ∀ i, Question (P i)) {out : α → Bits}

theorem properWord (R : ∀ i, Relaxation (A i) (Q i) (x i) (y i))
    (he : ∀ i, z i = .proper (Q i) (R i))
    (k : ∀ {β : Type} (e : β → α), AtCenters (Γ.reindex e)
      (fun i => π (e i)) (fun i => c (e i)) (fun i => R (e i)) →
      Word (Γ.reindex e) (out ∘ e)) : Word Γ out := by
  apply h.word (e := id) ⟨id,fun _ _ => rfl⟩
  constructor
  · intro β e Q' R' eq b
    have u : Q' = fun i => Q (e i) := funext fun i =>
      (Outcome.proper.inj ((eq i).symm.trans (he (e i)))).1
    subst Q'
    have t : R' = fun i => R (e i) := funext fun i => eq_of_heq
      (Outcome.proper.inj ((eq i).symm.trans (he (e i)))).2
    subst R'
    exact k e b
  intro β e Q' strict W eq _
  apply (Word.const _ []).congr
  intro i
  exact nomatch (eq i).symm.trans (he (e i))

theorem cutWord (strict : ∀ i, (A i).joint (Q i) (x i) (y i) ≠ Set.univ)
    (W : ∀ i, Queries (Q i) (x i) (y i) (s i) (n i) (p i))
    (he : ∀ i, z i = .cut (Q i) (strict i) (W i))
    (k : ∀ {β : Type} (e : β → α), Executable (Γ.reindex e)
      (fun i => v (e i)) (fun i => W (e i)) →
      Word (Γ.reindex e) (out ∘ e)) : Word Γ out := by
  apply h.word (e := id) ⟨id,fun _ _ => rfl⟩
  constructor
  · intro β e Q' R eq _
    apply (Word.const _ []).congr
    intro i
    exact nomatch (eq i).symm.trans (he (e i))
  intro β e Q' strict' W' eq b
  have u : Q' = fun i => Q (e i) := funext fun i =>
    (Outcome.cut.inj ((eq i).symm.trans (he (e i)))).1
  subst Q'
  have t : W' = fun i => W (e i) := funext fun i => eq_of_heq
    (Outcome.cut.inj ((eq i).symm.trans (he (e i)))).2
  subst W'
  exact k e b

end Observed

section Run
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
    (h : Situated Γ t l P b c x y)
include h

theorem observed (proper : ∀ i, ∃ j, (P i).centralizer (x i j) ≠ ⊤)
    (a : ∀ i, Forest.Displayed (f i)) (masks : Word Γ (fun i => DomainWire.encode (a i))) :
    Observed Γ (fun i => ordered (f i)) (fun i => labels ((ρ i).stabilizer (o i))) c
      (fun i => run (o i) (t i) (h.reach i) (l i) (h.anchor.top i)
        (P i) (b i) (c i) (x i) (y i) (h.one i) (h.two i) (proper i) (a i)) :=
  ⟨h.anchor.display.algebra,fun inc => (h.weaken inc).by_run
    (fun _ => proper _) (fun _ => a _) (masks.weaken inc)⟩

end Situated
end Run
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
