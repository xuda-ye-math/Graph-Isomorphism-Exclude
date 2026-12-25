module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Chosen

@[expose] public section

/-!
# Dispatching the six moving-center probes

Stop at the first useful test. If both directions are free on every
omitted factor, solve directly using the proved orbit bound.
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

private theorem by_seek {z : ∀ i, Outcome (Chart.centered (o i) (t i) (h.reach i))
      (P i) (x i) (y i) (q i).degree (n i) (p i)}
    (w : Branches Γ (fun i => ordered (f i)) (fun i => labels ((ρ i).stabilizer (o i))) c z out)
    (eq : ∀ i j (e : Centers.seek (d i).parts (P i)
        (Chart.centered (o i) (t i) (h.reach i)) (o i) (x i) (y i) rev = some j),
      z i = selected (Chart.centered (o i) (t i) (h.reach i)) (l i) (h.anchor.top i)
        (P i) (b i) (c i) (x i) (y i) (h.one i) (d i) (lower i)
        (Centers.index (ρ i) (o i)) (o i) rev j e)
    (next : ∀ {β : Type} (e : β → α),
      (∀ i, Centers.seek (d (e i)).parts (P (e i))
        (Chart.centered (o (e i)) (t (e i)) (h.reach (e i))) (o (e i))
        (x (e i)) (y (e i)) rev = none) → Word (Γ.reindex e) (out ∘ e)) : Word Γ out := by
  let L := fun i => Centers.seek (d i).parts (P i)
    (Chart.centered (o i) (t i) (h.reach i)) (o i) (x i) (y i) rev
  apply cases_word (P := fun i => L i = none) (h.missed a rev)
  · exact next _ (fun i => i.property)
  let e := @Subtype.val α (fun i => L i ≠ none)
  choose j hj using fun i : {i // L i ≠ none} => Option.ne_none_iff_exists'.mp i.property
  exact (h.reindex e).by_selected (d := fun i => d (e i)) (Word.reindex a e) rev
    (fun i => lower (e i)) j hj (w.reindex e (fun i => eq (e i) (j i) (hj i)))

theorem by_product (proper : ∀ i, ∃ j, (P i).centralizer (x i j) ≠ ⊤)
    (w : Branches Γ (fun i => ordered (f i)) (fun i => labels ((ρ i).stabilizer (o i))) c
      (fun i => product (Chart.centered (o i) (t i) (h.reach i)) (l i) (h.anchor.top i)
        (P i) (b i) (c i) (x i) (y i) (h.one i) (h.two i) (proper i) (d i) (lower i)
        (Centers.index (ρ i) (o i)) (o i)) out) : Word Γ out := by
  apply h.by_seek a false lower w
  · intro i j e
    unfold product
    split
    · rename_i _ h
      obtain rfl := Option.some.inj (e.symm.trans h)
      rfl
    · rename_i h
      exact (Option.some_ne_none _ (e.symm.trans h)).elim
  intro β e he
  apply (h.reindex e).by_seek (d := fun i => d (e i)) (Word.reindex a e) true
    (fun i => lower (e i)) (w.reindex e (fun _ => rfl))
  · intro i j g
    unfold product
    split
    · rename_i _ h
      exact (Option.some_ne_none _ (h.symm.trans (he i))).elim
    split
    · rename_i _ h
      obtain rfl := Option.some.inj (g.symm.trans h)
      rfl
    · rename_i h
      exact (Option.some_ne_none _ (g.symm.trans h)).elim
  intro δ g hg
  let v := e ∘ g
  have bound := fun i => orbit_bound (Chart.centered (o (v i)) (t (v i)) (h.reach (v i)))
    (P (v i)) (x (v i)) (y (v i)) (d (v i)) (o (v i)) (he (g i)) (hg i)
    (Centers.index (ρ (v i)) (o (v i)))
  refine (h.reindex v).by_direct (fun i => proper (v i)) bound (w.reindex v ?_)
  intro i
  unfold product
  split
  · rename_i _ h
    exact (Option.some_ne_none _ (h.symm.trans (he (g i)))).elim
  split
  · rename_i _ h
    exact (Option.some_ne_none _ (h.symm.trans (hg i))).elim
  rfl

end Situated
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
