module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Assembly

@[expose] public section

/-!
# Reading an indexed family of smaller requests

The two endpoint indices and the tail index select one concrete
request, including its degree and budget. The replies at a given
pair of indices supply one coset in the common stabilizer.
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


variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {H K C V : α → Type} [∀ i, Group (H i)] [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {B : ∀ i, Coefficients (K i) (H i) (C i)} {P : ∀ i, Anchor (B i) (V i)}
    {Q : ∀ i, Question (P i)}
    {u s n p : α → ℕ} {x y : ∀ i, Fin (u i) → V i}

structure Executable (Γ : Formula.Context α) (v : ∀ i, H i →* Perm (s i))
    (W : ∀ i, Queries (Q i) (x i) (y i) (s i) (n i) (p i)) : Prop where
  count : Num Γ (fun i => (W i).count)
  submit : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a b : ∀ i, Fin (u (e i)), Num Δ (fun i => (a i).val) → Num Δ (fun i => (b i).val) →
    ∀ r : ∀ i, Fin (W (e i)).count, Num Δ (fun i => (r i).val) →
      Double.Read Δ (fun i => (W (e i)).job (a i) (b i) (r i)) ∧
      Num Δ (fun i => ((W (e i)).job (a i) (b i) (r i)).degree) ∧
      Num Δ (fun i => 2 ^ ((W (e i)).job (a i) (b i) (r i)).degree)
  combine : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a b : ∀ i, Fin (u (e i)), Num Δ (fun i => (a i).val) → Num Δ (fun i => (b i).val) →
    ∀ t : ∀ i r, ((W (e i)).job (a i) (b i) r).q.Reply,
      Word (Δ.bindFin fun i => (W (e i)).count) (fun z =>
        Solvable.reply ((W (e z.1)).job (a z.1) (b z.1) z.2).u (t z.1 z.2).answer) →
      Word Δ (fun i =>
        Solvable.reply (v (e i)) ((W (e i)).combine (a i) (b i) (t i)).answer)

namespace Executable

variable {v : ∀ i, H i →* Perm (s i)}
    {W : ∀ i, Queries (Q i) (x i) (y i) (s i) (n i) (p i)}
    (z : Executable Γ v W)
include z

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Executable Δ (fun i => v (e i)) (fun i => W (e i)) where
  count := z.count.weaken f
  submit t := z.submit (e := e ∘ _) ⟨t.port ∘ f.port,fun k i =>
    (t.value (f.port k) i).trans (f.value k _)⟩
  combine t := z.combine (e := e ∘ _) ⟨t.port ∘ f.port,fun k i =>
    (t.value (f.port k) i).trans (f.value k _)⟩

omit z in
theorem reverse [∀ i, Finite (C i)] {R : ∀ i, Question (P i).flip}
    {Y : ∀ i, Queries (R i) (x i) (y i) (s i) (n i) (p i)}
    (w : Executable Γ v Y) : Executable Γ v (fun i => (Y i).reverse) :=
  ⟨w.count,w.submit,w.combine⟩

end Executable

structure Indexed (Γ : Formula.Context α) {u : α → ℕ} (f : ∀ i, Fin (u i) → Bits) : Prop where
  get : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Fin (u (e i)), Num Δ (fun i => (a i).val) →
      Word Δ (fun i => f (e i) (a i))

namespace Indexed

variable {f : ∀ i, Fin (u i) → Bits} (h : Indexed Γ f)
include h

theorem atIndex (a : ∀ i, Fin (u i)) (ha : Num Γ (fun i => (a i).val)) :
    Word Γ (fun i => f i (a i)) := h.get (e := id) ⟨id,fun _ _ => rfl⟩ a ha

theorem weaken {e : β → α} (i : Inclusion Γ Δ e) :
    Indexed Δ (fun z => f (e z)) :=
  ⟨fun t => h.get (e := e ∘ _) ⟨t.port ∘ i.port,fun k j => (t.value (i.port k) j).trans (i.value k _)⟩⟩

end Indexed
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
