module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Projection

@[expose] public section

/-!
# Deciding whether a projected test is useful

One identity transfer, the supplied source generators, and a separate
rank test on the coefficient kernel suffice. All calculations use the
prime-coordinate images of the original vectors.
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
    {B : ∀ i, Coefficients (K i) (G i) (C i)}
open GI.Faithful

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Module (ZMod (p i)) (V i)] in
theorem passes {P : ∀ i, Anchor (B i) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {Q : ∀ i, Question (P i)} {x y : ∀ i, V i} {g : ∀ i, G i}
    (r : ∀ i, (Q i).Reply (x i) (y i) (g i))
    (hr : Word Γ (fun i => unitCode (c i) (r i).unit)) :
    Num Γ (fun i => bit (g i ∈ (Q i).solutions (x i) (y i))) :=
  (present hr).congr fun i => congrArg bit (propext (r i).present)

namespace Presented

variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {s : α → ℕ} {u : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    (h : Presented Γ P b c u l)

include h

theorem full (Q : ∀ i, Question (P i)) (x y : ∀ i, V i)
    (target : Num Γ (fun i => bit (1 ∈ (Q i).solutions (x i) (y i))))
    (source : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit ((l z.1).get z.2 ∈ (Q z.1).solutions (x z.1) (x z.1)))) :
    Num Γ (fun i => bit ((Q i).solutions (x i) (y i) = Set.univ)) := by
  refine (bit_and target (allFin
    (P := fun i j => (l i).get j ∈ (Q i).solutions (x i) (x i)) h.count source)).congr fun i => ?_
  apply congrArg bit
  apply propext
  rw [(Q i).full_iff _ _ _ (h.top i)]
  exact and_congr_right fun _ => ⟨fun e g hg => by
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
      exact e j,fun e j => e _ (List.get_mem _ _)⟩

variable [∀ i, Finite (V i)] [∀ i, Finite (C i)]
    {H : ∀ i, Subgroup (G i)} [∀ i, (H i).Normal]
    (w : ∀ i, H i ≤ (B i).σ.ker) (a : ∀ i, List (H i))
    (top : ∀ i, listGroup (a i) = ⊤)
    (ha : PermList Γ (fun i => (a i).map ((u i).comp (H i).subtype)))
    (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (one : ∀ i, (P i).read (x i) = 1) (rev : Bool)
include ha top hx hy one

theorem reply (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => unitCode (c i)
      ((P i).projectedReply (b i) (c i) (w i) (a i) (top i)
        (x i) (y i) (one i) (g i) rev).unit) :=
  h.display.answer x y g hx (h.shift y hy g hg) one w a top (h.rows w a ha) rev

theorem accepts (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Num Γ (fun i => bit (g i ∈ ((P i).projected (w i) rev).solutions (x i) (y i))) :=
  passes (fun i => (P i).projectedReply (b i) (c i) (w i) (a i) (top i)
    (x i) (y i) (one i) (g i) rev) (h.reply w a top ha x y hx hy one rev g hg)

theorem success :
    Num Γ (fun i => bit (((P i).projected (w i) rev).solutions (x i) (y i) = Set.univ)) := by
  have e : Scan.Table Γ (fun i => u i 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i => by simp only [map_one]
  refine h.full _ x y (h.accepts w a top ha x y hx hy one rev (fun _ => 1) e) ?_
  let t := fun i => (l i).length
  exact (h.liftFin t).accepts (fun z => w z.1) (fun z => a z.1) (fun z => top z.1)
    (Word.liftFin ha t) (fun z => x z.1) (fun z => x z.1) (hx.liftFin t) (hx.liftFin t)
    (fun z => one z.1) rev (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun i => u i) h.labels h.degree)

theorem flat : Num Γ (fun i => bit
    (((P i).projected (w i) rev).solutions (x i) (y i) = Set.univ ∧
      ((P i).projected (w i) rev).D (x i) = ⊤)) :=
  bit_and (h.success w a top ha x y hx hy one rev)
    (h.display.unrestricted x hx w a top (h.rows w a ha) rev)

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
