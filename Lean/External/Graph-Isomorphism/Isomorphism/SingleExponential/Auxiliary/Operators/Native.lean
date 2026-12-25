module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Ready

@[expose] public section

/-!
# Reading a native leaf at one displayed endpoint

A leaf has a coefficient table, a displayed subalgebra and a
transfer. Source lifts and motion pullbacks are computed for any
visible label. For a single fixed center the pullback is identity.
The chart motion has unit twist and unit identity.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection


open GI.Faithful

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p m s : α → ℕ} [∀ i, Fact (p i).Prime]
    {G C : α → Type} [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (ZMod (p i)) (C i)]

abbrev Kernel (Γ : Formula.Context α)
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (D : ∀ i, Subalgebra (ZMod (p i)) (C i)) :=
  Map Γ (fun i => (standardBasis (c i) (D i).toSubmodule).2) c
    (fun i => (D i).toSubmodule.subtype)

structure Native (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (s i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (pull : ∀ i, G i → C i →ₗ[ZMod (p i)] C i)
    (D : ∀ i, Subalgebra (ZMod (p i)) (C i))
    (U : ∀ i, G i → (C i)ˣ) (T : ∀ i, (C i)ˣ) : Prop where
  algebra : Nonunit.Visible Γ c
  kernel : Kernel Γ c D
  target : Word Γ (fun i => vector (c i) (T i).val)
  atLabel : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => u (e i) (g i)) →
      Word Δ (fun i => vector (c (e i)) (U (e i) (g i)).val) ∧
      Map Δ (fun i => c (e i)) (fun i => c (e i)) (fun i => pull (e i) (g i))

variable {K V : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {P : ∀ i, Anchor (Coefficients.constant (K := K i) (G := G i) (C := C i)) (V i)}
    {x y : ∀ i, V i} {Q : ∀ i, Question (P i)}

abbrev FixedNative (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (s i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (R : ∀ i, Relaxation (Chart.single (G i)) (Q i) (fun _ => x i) (fun _ => y i)) :=
  Native Γ u c (fun _ _ => LinearMap.id)
    (fun i => ((Q i).D (x i)).restrictScalars (ZMod (p i)))
    (fun i => (R i).U ()) (fun i => (R i).V ())

theorem supplied {u : ∀ i, G i →* Perm (s i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (full : ∀ i, (Q i).solutions (x i) (y i) = Set.univ)
    (proper : ∀ i, (Q i).D (x i) ≠ ⊤)
    (a : ∀ i g, (Q i).Reply (x i) (x i) g) (t : ∀ i, (Q i).Reply (x i) (y i) 1)
    (hc : Nonunit.Visible Γ c)
    (hd : Kernel Γ c (fun i => ((Q i).D (x i)).restrictScalars (ZMod (p i))))
    (ht : Word Γ (fun i => unitCode (c i) (t i).unit))
    (ha : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => u (e i) (g i)) →
        Word Δ (fun i => unitCode (c (e i)) (a (e i) (g i)).unit)) :
    FixedNative Γ u c (fun i => supply (Q i) (full i) (proper i) (a i) (t i)) := by
  refine ⟨hc,hd,value ht _ (fun _ => (Option.some_get _).symm),?_⟩
  intro β Δ e inc g hg
  exact ⟨value (ha inc g hg) _ (fun _ => (Option.some_get _).symm),
    Map.identity (hd.target.weaken inc)⟩

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
