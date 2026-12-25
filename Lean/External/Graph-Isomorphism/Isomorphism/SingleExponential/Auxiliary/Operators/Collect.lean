module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Routes

@[expose] public section

/-!
# Restoring a compatible table on the original domain

Conjugate each subgroup generator by the inverse source transporter.
Shift a surviving representative by the relative transporter. The
same physical table solver used for the component tests can then
return a non-full coset on the original labels.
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
    {G : α → Type} [∀ i, Group (G i)] {s u : α → ℕ}
    {π : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    {ρ : ∀ i, RightAction (G i) (Fin (u i))} {t : ∀ i, Fin (u i) → G i}
variable {o : ∀ i, Fin (u i)}

theorem Routes.translate (h : Routes Γ π l ρ t)
    (a b : ∀ i, Fin (u i)) (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (c : ∀ i, Option (GeneratorCoset ((ρ i).stabilizer (o i))))
    (hc : Word Γ (fun i => Solvable.reply ((π i).comp ((ρ i).stabilizer (o i)).subtype) (c i))) :
    Word Γ (fun i => Solvable.reply (π i) (GI.FiniteAlgebra.Dispatch.Result.shift
      (Centers.conjugate (ρ i) (o i) (t i (a i))) ((t i (a i))⁻¹ * t i (b i)) (c i))) := by
  let v := fun i => (π i).comp ((ρ i).stabilizer (o i)).subtype
  let f := fun i => Centers.conjugate (ρ i) (o i) (t i (a i))
  have left : Scan.Table Γ (fun i => π i (t i (a i))) := h.transport.atIndex a ha
  have right : Scan.Table Γ (fun i => π i (t i (b i))) := h.transport.atIndex b hb
  have conv : EqualizerRAM.Convert Γ v (fun i => (π i).comp (f i)) := by
    refine ⟨h.degree,?_⟩
    intro β Δ e r hr g hg
    have hs := h.degree.pull e r hr
    have ht := Word.pull left e r hr
    apply Word.congr ((((Scan.Table.inv ht hs).mul hg hs).mul ht hs))
    intro i
    simp [f,v,Centers.conjugate]
  refine Solvable.shift π f (fun i => (t i (a i))⁻¹ * t i (b i)) c h.degree ?_ (conv.reply c hc)
  exact Word.congr ((left.inv h.degree).mul right h.degree) fun i => by simp only [map_inv,map_mul]

variable {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (C i)}
    {P : ∀ i, Anchor (B i) (V i)} {Q : ∀ i, Question (P i)}
    {n p : α → ℕ} {x y : ∀ i, Fin (u i) → V i}
    {W : ∀ i, Queries (Q i) (x i) (y i) (s i) (n i) (p i)}

structure Returned (Γ : Formula.Context α)
    (W : ∀ i, Queries (Q i) (x i) (y i) (s i) (n i) (p i))
    (z : ∀ i, (W i).Reply) : Prop where
  get : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a b : ∀ i, Fin (u (e i)), Num Δ (fun i => (a i).val) → Num Δ (fun i => (b i).val) →
    ∀ r : ∀ i, Fin (W (e i)).count, Num Δ (fun i => (r i).val) →
      Word Δ (fun i => Solvable.reply ((W (e i)).job (a i) (b i) (r i)).u
        (z (e i) (a i) (b i) (r i)).answer)

variable [∀ i, DecidableEq (G i)]
    (h : Routes Γ π l ρ t) (ht : ∀ i j, (ρ i).act (o i) (t i j) = j)
    (w : Executable Γ (fun i => (π i).comp ((ρ i).stabilizer (o i)).subtype) W)
    {z : ∀ i, (W i).Reply} (r : Returned Γ W z)
include h w r

theorem table :
    SmallTable.Visible Γ (fun i => (W i).problem (ht i) (π i) (h.faithful i) (l i)
      (h.top i) (z i)) := by
  refine ⟨h.degree,h.budget,h.count,h.gens,h.action,?_⟩
  intro β Δ e j a b ha hb
  let m := fun i => (W (e i)).count
  have raw := r.get (Δ := Δ.bindFin m) (e := e ∘ Sigma.fst)
    ⟨some ∘ j.port,fun u i => j.value u i.1⟩ (fun i => a i.1) (fun i => b i.1)
    (ha.liftFin m) (hb.liftFin m) Sigma.snd (Num.finIndex Δ m)
  have combined := w.combine j a b ha hb (fun i => z (e i) (a i) (b i)) raw
  exact (h.weaken j).translate (o := fun i => o (e i)) a b ha hb
    (fun i => ((W (e i)).combine (a i) (b i) (z (e i) (a i) (b i))).answer) combined

theorem restore (S : SmallTable.Solver)
    (strict : ∀ i, (Chart.centered (o i) (t i) (ht i)).joint (Q i) (x i) (y i) ≠ Set.univ) :
    Word Γ (fun i => Solvable.reply (π i) ((W i).restore (ht i) (π i) (h.faithful i)
      (l i) (h.top i) (z i) S (strict i)).answer) :=
  S.physical (table h ht w r)

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
