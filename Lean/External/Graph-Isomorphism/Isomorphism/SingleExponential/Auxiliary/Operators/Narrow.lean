module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Selected

@[expose] public section

/-!
# Scanning both directions

The two finite searches are evaluated in order. With no useful
index in either direction, perfectness of the normalized factors
justifies the stationary branch.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Presented

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Finite (V i)] [∀ i, Finite (C i)]
    {P : ∀ i, Anchor (Coefficients.constant (K := K i) (G := (f i).K) (C := C i)) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Presented Γ P b c (fun i => ordered (f i)) (fun i => (f i).localList))
variable (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (one : ∀ i, (P i).read (x i) = 1)
    (two : ∀ i, (P i).read (y i) = 1)
    (hb : Num Γ (fun i => 2 ^ (q i).degree)) {out : α → Bits}
variable (a : DomainWire.Listed Γ d) (small : ∀ i l, 12 * (d i).parts.n l ≤ (q i).degree)
    (rev : Bool)

include h hx hy one hb a

private theorem by_seek
    {t : ∀ i, Result (P i) (x i) (y i) (q i).degree (n i) (p i)}
    (z : Continuation Γ (fun i => ordered (f i)) c t out)
    (eq : ∀ i j (e : Narrow.seek (d i).parts (small i) (P i) (x i) (y i) rev = some j),
      t i = selected (d i) (b i) (c i) (x i) (y i) (small i) (P i) (one i) rev j e)
    (next : ∀ {β : Type} (e : β → α),
      (∀ i, Narrow.seek (d (e i)).parts (small (e i)) (P (e i)) (x (e i)) (y (e i)) rev = none) →
      Word (Γ.reindex e) (out ∘ e)) : Word Γ out := by
  let L := fun i => Narrow.seek (d i).parts (small i) (P i) (x i) (y i) rev
  apply cases_word (P := fun i => L i = none) (h.missed x y hx hy one a small rev)
  · exact next _ (fun i => i.property)
  let e := @Subtype.val α (fun i => L i ≠ none)
  choose j hj using fun i : {i // L i ≠ none} => Option.ne_none_iff_exists'.mp i.property
  exact (h.reindex e).by_selected (d := fun i => d (e i)) (fun i => x (e i)) (fun i => y (e i))
    (hx.reindex e) (hy.reindex e) (fun i => one (e i)) (hb.reindex e)
    (Word.reindex a e) (fun i => small (e i)) rev j hj
    (z.reindex e (fun i => eq (e i) (j i) (hj i)))

include two in
theorem by_narrow (z : Continuation Γ (fun i => ordered (f i)) c (fun i =>
    narrow (d i) (b i) (c i) (x i) (y i) (small i) (P i) (one i) (two i)) out) :
    Word Γ out := by
  apply h.by_seek x y hx hy one hb a small false z
  · intro i j e
    unfold narrow
    split
    · rename_i _ h
      obtain rfl := Option.some.inj (e.symm.trans h)
      rfl
    · rename_i h
      exact (Option.some_ne_none _ (e.symm.trans h)).elim
  intro β e he
  apply (h.reindex e).by_seek (d := fun i => d (e i)) (fun i => x (e i))
    (fun i => y (e i)) (hx.reindex e) (hy.reindex e) (fun i => one (e i)) (hb.reindex e)
    (Word.reindex a e) (fun i => small (e i)) true (z.reindex e (fun _ => rfl))
  · intro i j g
    unfold narrow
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
  let _ : ∀ i, Finite (q i).G := fun i => (q i).D.finite
  have fixed := fun i => Narrow.fixed (d (v i)).parts (small (v i)) (P (v i))
    (x (v i)) (y (v i)) (he (g i)) (hg i)
  refine (h.reindex v).by_stationary (fun i => x (v i)) (fun i => y (v i))
    (hx.reindex v) (hy.reindex v) (fun i => one (v i)) (fun i => two (v i)) fixed
    (z.reindex v ?_)
  intro i
  unfold narrow
  split
  · rename_i _ h
    exact (Option.some_ne_none _ (h.symm.trans (he (g i)))).elim
  split
  · rename_i _ h
    exact (Option.some_ne_none _ (h.symm.trans (hg i))).elim
  rfl

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
