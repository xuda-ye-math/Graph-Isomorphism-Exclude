module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Narrow

@[expose] public section

/-!
# The complete fixed-center reduction on a displayed frame

Read the tag and the ordered masks from the same packet produced by
forest normalization. No auxiliary factor lists are supplied.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}

private theorem product {q : Instance} {f : Frame Forest.history q} (a : Forest.Displayed f)
    (h : DomainWire.hasParts a) :
    ∃ hp k d small w lo hi,
      a = .product hp k d small w lo hi := by
  cases a with
  | trivial => exact False.elim h
  | product hp k d s w l u => exact ⟨hp,k,d,s,w,l,u,rfl⟩

theorem by_displayed (a : ∀ i, Forest.Displayed (f i))
    (masks : Word Γ (fun i => DomainWire.encode (a i))) {out : α → Bits}
    (trivial : ∀ {β : Type} (e : β → α) (h : ∀ i, Subsingleton (f (e i)).K),
      (∀ i, a (e i) = .trivial (h i)) → Word (Γ.reindex e) (out ∘ e))
    (parts : ∀ {β : Type} (e : β → α) (hp : ∀ i, 0 < (q (e i)).degree) (k : β → ℕ)
      (d : ∀ i, Forest.Display (f (e i)) (Fin (k i)))
      (small : ∀ i l, 12 * (d i).parts.n l ≤ (q (e i)).degree)
      (w : ∀ i, Forest.Display (f (e i)) (Fin 3))
      (lo : ∀ i l, (q (e i)).degree ≤ 4 * (w i).parts.n l)
      (hi : ∀ i l, 2 * (w i).parts.n l ≤ (q (e i)).degree),
      (∀ i, a (e i) = .product (hp i) (k i) (d i) (small i) (w i) (lo i) (hi i)) →
      DomainWire.Listed (Γ.reindex e) d → DomainWire.Listed (Γ.reindex e) w →
      Word (Γ.reindex e) (out ∘ e)) : Word Γ out := by
  let P := fun i => DomainWire.hasParts (a i)
  apply cases_word (P := P) (DomainWire.tag a masks)
  · let e := @Subtype.val α P
    choose hp k d small w lo hi he using fun i : Subtype P => product (a (e i)) i.property
    have hw : Word (Γ.reindex e) (fun i => DomainWire.packet (d i) (w i)) :=
      (masks.reindex e).congr fun i => by rw [Function.comp_apply,he]; rfl
    obtain ⟨x,y⟩ := DomainWire.read hw
    exact parts e hp k d small w lo hi he x y
  let e := @Subtype.val α (fun i => ¬P i)
  have h (i : {i // ¬P i}) : ∃ s, a (e i) = .trivial s := by
    cases eq : a (e i) with
    | trivial s => exact ⟨s,rfl⟩
    | product => exact (i.property (by change DomainWire.hasParts (a (e i)); rw [eq]; trivial)).elim
  choose s hs using h
  exact trivial e s hs

namespace Presented

variable {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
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

include h hx hy one two hb

theorem by_fixedCenter (a : ∀ i, Forest.Displayed (f i))
    (masks : Word Γ (fun i => DomainWire.encode (a i)))
    (z : Continuation Γ (fun i => ordered (f i)) c (fun i =>
      fixedCenter (b i) (c i) (x i) (y i) (P i) (one i) (two i) (a i)) out) :
    Word Γ out := by
  apply by_displayed a masks
  · intro β e v he
    have fixed : ∀ i g, (P (e i)).ρ.act g (x (e i)) = x (e i) :=
      fun i g => ((v i).elim g 1).symm ▸ (P (e i)).ρ.act_one (x (e i))
    apply (h.reindex e).by_stationary (fun i => x (e i)) (fun i => y (e i))
      (hx.reindex e) (hy.reindex e) (fun i => one (e i)) (fun i => two (e i)) fixed
    exact z.reindex e (fun i => by rw [he]; rfl)
  intro β e hp k d small w lo hi he hd _
  apply (h.reindex e).by_narrow (d := d) (fun i => x (e i)) (fun i => y (e i))
    (hx.reindex e) (hy.reindex e) (fun i => one (e i)) (fun i => two (e i))
    (hb.reindex e) hd small
  exact z.reindex e (fun i => by rw [he]; rfl)

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
