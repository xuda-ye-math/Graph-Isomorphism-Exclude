module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Native

@[expose] public section

/-!
# Extracting the successful relaxation

Once a full test has been identified, compute the kernel basis
and the actual unit lifts. A stationary exact comparison uses
the same extraction with the bare opposite algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K G C V : α → Type} [∀ i, Field (K i)] [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
open GI.Faithful

namespace Presented

section

variable {B : ∀ i, Coefficients (K i) (G i) (C i)} {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {s : α → ℕ} {u : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    (h : Presented Γ P b c u l)
variable (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (one : ∀ i, (P i).read (x i) = 1)
    (two : ∀ i, (P i).read (y i) = 1)

include h hx one

theorem exactKernel :
    Kernel Γ c (fun i => ((P i).centralizer (x i)).restrictScalars (ZMod (p i))) := by
  have e : (fun i => (P i).bare.algebra (x i)) = (fun i => (P i).centralizer (x i)) :=
    funext fun i => (P i).bare_algebra (one i)
  have t : Kernel Γ c (fun i => ((P i).bare.algebra (x i)).restrictScalars (ZMod (p i))) :=
    h.display.kernel x hx (fun i => (P i).bare) h.display.bare
  exact (congrArg (fun D : ∀ i, Subalgebra (K i) (C i) =>
    Kernel Γ c (fun i => (D i).restrictScalars (ZMod (p i)))) e).mp t

theorem unrestricted :
    Num Γ (fun i => bit ((P i).centralizer (x i) = ⊤)) :=
  (Components.topTest _ (h.exactKernel x hx one)).congr fun i =>
    congrArg bit (propext (restricted_top (ZMod (p i)) _))

variable [∀ i, Finite (V i)] [∀ i, Finite (C i)]
include hy

section

include two

theorem direct (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => unitCode (c i)
      ((P i).direct (b i) (c i) (x i) (y i) (one i) (two i) (g i)).unit) :=
  h.display.direct x y g hx (h.shift y hy g hg) one two

theorem transfer :
    Num Γ (fun i => bit (1 ∈ (P i).exactTest.solutions (x i) (y i))) :=
  passes (fun i => (P i).direct (b i) (c i) (x i) (y i) (one i) (two i) 1)
    (h.direct x y hx hy one two (fun _ => 1)
      (Word.congr (Scan.Table.identity h.degree) fun i => by simp only [map_one]))

end

end

variable {P : ∀ i, Anchor (Coefficients.constant (K := K i) (G := G i) (C := C i)) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {s : α → ℕ} {u : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    (h : Presented Γ P b c u l)
variable (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (one : ∀ i, (P i).read (x i) = 1)
    (two : ∀ i, (P i).read (y i) = 1)

include h hx one

variable [∀ i, Finite (V i)] [∀ i, Finite (C i)]
include hy

section

include two

theorem exactNative (e : ∀ i, (P i).exactTest.solutions (x i) (y i) = Set.univ)
    (t : ∀ i, (P i).centralizer (x i) ≠ ⊤) :
    FixedNative Γ u c (fun i => supply (P i).exactTest (e i) (t i)
      ((P i).direct (b i) (c i) (x i) (x i) (one i) (one i))
      ((P i).direct (b i) (c i) (x i) (y i) (one i) (two i) 1)) := by
  refine supplied e t _ _ h.display.algebra (h.exactKernel x hx one) ?_ ?_
  · exact h.direct x y hx hy one two (fun _ => 1)
      (Word.congr (Scan.Table.identity h.degree) fun i => by simp only [map_one])
  intro β Δ f inc g hg
  exact (h.weaken inc).direct (fun i => x (f i)) (fun i => x (f i))
    (hx.weaken inc) (hx.weaken inc) (fun i => one (f i)) (fun i => one (f i)) g hg

end

variable {H : ∀ i, Subgroup (G i)} [∀ i, (H i).Normal]
    (w : ∀ i, H i ≤ (1 : G i →* K i ≃+* K i).ker)
    (a : ∀ i, List (H i)) (top : ∀ i, listGroup (a i) = ⊤)
    (ha : PermList Γ (fun i => (a i).map ((u i).comp (H i).subtype)))
    (rev : Bool)
include top ha

theorem projectedNative
    (e : ∀ i, ((P i).projected (w i) rev).solutions (x i) (y i) = Set.univ)
    (t : ∀ i, ((P i).projected (w i) rev).D (x i) ≠ ⊤) :
    FixedNative Γ u c (fun i => supply ((P i).projected (w i) rev) (e i) (t i)
      (fun g => (P i).projectedReply (b i) (c i) (w i) (a i) (top i)
        (x i) (x i) (one i) g rev)
      ((P i).projectedReply (b i) (c i) (w i) (a i) (top i) (x i) (y i) (one i) 1 rev)) := by
  refine supplied e t _ _ h.display.algebra
    (h.display.projection x hx w a top (h.rows w a ha) rev) ?_ ?_
  · exact h.reply w a top ha x y hx hy one rev (fun _ => 1)
      (Word.congr (Scan.Table.identity h.degree) fun i => by simp only [map_one])
  intro β Δ f inc g hg
  exact (h.weaken inc).reply (fun i => w (f i)) (fun i => a (f i))
    (fun i => top (f i)) (Word.weaken ha inc) (fun i => x (f i)) (fun i => x (f i))
    (hx.weaken inc) (hx.weaken inc) (fun i => one (f i)) rev g hg

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
