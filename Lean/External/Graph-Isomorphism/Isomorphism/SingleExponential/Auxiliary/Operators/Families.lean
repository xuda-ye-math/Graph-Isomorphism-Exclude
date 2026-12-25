module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Queries

@[expose] public section

/-!
# Sending and restoring a supported family

Every requested tail is read from the common transversal. Its inverse
acts on the target in prime coordinates. A bounded membership table
returns the smaller labels to the original support before the merge.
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


open GI.Position.BudgetTest

private theorem extend {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {G : α → Type} [∀ i, Group (G i)] {n m : α → ℕ}
    {u : ∀ i, G i →* Perm (n i)} {v : ∀ i, G i →* Perm (m i)}
    (h : EqualizerRAM.Convert Γ u v) {e : β → α} (t : Inclusion Γ Δ e) :
    EqualizerRAM.Convert Δ (fun i => u (e i)) (fun i => v (e i)) :=
  ⟨h.degree.weaken t,fun f r hf => h.atPoint (e ∘ f) (r ∘ t.port)
    (fun j i => (hf (t.port j) i).trans (t.value j _))⟩

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}
    {H : ∀ i, Subgroup (f i).K} {l : ∀ i, List (H i)}
variable {p n m u : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Finite (V i)] [∀ i, Finite (C i)] [∀ i, Finite (K i)]
    {B : ∀ i, Coefficients (K i) (H i) (C i)}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Presented Γ P b c (fun i => labels (H i)) l)
variable (v : Domain Γ d r) (w : Domain Γ d (fun i => (r i)ᶜ))
    (hu : ∀ i, (H i).index ≤ u i)
    (hd : ∀ i, 4 * ((d i).domain (r i)ᶜ).card ≤ 3*(q i).degree)
    (pos : ∀ i, 0 < n i) (x y : ∀ i, Fin (u i) → V i)
    (one : ∀ i j, (P i).read (x i j) = 1)
    (hx : Indexed Γ (fun i j => vector (b i) (x i j)))
    (hy : Indexed Γ (fun i j => vector (b i) (y i j)))
    (hb : Num Γ (fun i => 2 ^ (q i).degree)) (hn : Num Γ u)

include h v w hx hy hb hn

theorem execute :
    Executable Γ (fun i => labels (H i)) (fun i =>
      queries (d i) (l i) (h.top i) (r i) (hu i) (hd i) (P i) (b i) (c i)
        (pos i) (x i) (y i) (one i)) := by
  let L := fun i => tails (d i) (l i) (h.top i) (r i) (u := u i)
  let N := fun i => (L i).length
  have reps := representatives l h.top h.degree h.labels v w hu hb hn
  have len := Atom.Probe.count (l := L) (f := fun i => labels (H i)) reps
  have ol := original l h.top h.degree h.labels v
  have rl := restricted l h.top h.degree h.labels w
  have back := convert l h.top h.degree h.labels w
  have deg := Domain.degree w
  refine ⟨len,?_,?_⟩
  · intro β Δ e t a z ha hz g hg
    have tail := Atom.Probe.get (l := fun i => L (e i)) (f := fun i => labels (H (e i)))
      (Word.weaken reps t) (h.degree.weaken t) (i := g) hg
    have target := (h.weaken t).shift (fun i => y (e i) (z i)) (hy.get t z hz)
      (fun i => (L (e i)).get (g i)) tail
    refine ⟨?_,deg.weaken t,?_⟩
    · exact (h.weaken t).send
        (fun i => Centers.field_kernel (d (e i)).parts (H (e i)) (r (e i)) (B (e i)).σ)
        (fun i => Centers.gens (d (e i)) (H (e i)) (l (e i)) (h.top (e i)) (r (e i)))
        (fun i => Centers.gens_top (d (e i)) (H (e i)) (l (e i)) (h.top (e i)) (r (e i)))
        (Word.weaken ol t)
        (fun i => Centers.field_kernel (d (e i)).parts (H (e i)) (r (e i))ᶜ (B (e i)).σ)
        (fun i => Centers.cross (d (e i)).parts (H (e i)) disjoint_compl_left)
        (fun i => Centers.action (d (e i)) (H (e i)) (r (e i))ᶜ)
        (fun i => Centers.faithful (d (e i)) (H (e i)) (r (e i))ᶜ)
        (fun i => Centers.gens (d (e i)) (H (e i)) (l (e i)) (h.top (e i)) (r (e i))ᶜ)
        (fun i => Centers.gens_top (d (e i)) (H (e i)) (l (e i)) (h.top (e i)) (r (e i))ᶜ)
        (fun i => pos (e i)) _ _ (hx.get t a ha) target (deg.weaken t) (Word.weaken rl t)
        (extend back t)
    apply (Cap.capped (hb.weaken t) (deg.weaken t)).congr
    intro i
    apply min_eq_right
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [Fintype.card_fin]
    have := hd (e i)
    omega
  intro β Δ e t a z ha hz g hg
  let M := fun i => N (e i)
  let J := fun i => Centers.side (d i).parts (H i) (r i)ᶜ
  let A := fun i => Centers.commutators (d i) (H i) (l i) (r i)
  let B := fun i (j : Fin (M i)) => Centers.branch (J := J (e i)) (A (e i))
    ((L (e i)).get j) (g i j).answer
  have decoded := (extend back (Δ := Δ.bindFin M) (e := e ∘ Sigma.fst)
    ⟨some ∘ t.port,fun i j => t.value i j.1⟩).reply (fun j => (g j.1 j.2).answer) hg
  have tail := Atom.Probe.entries (l := fun i => L (e i)) (f := fun i => labels (H (e i)))
    (Word.weaken reps t) (h.degree.weaken t)
  have base := commutators l h.degree h.labels v
  have placed := branch (fun j : Σ i, Fin (M i) => labels (H (e j.1))) (fun j => A (e j.1))
    (fun j => (L (e j.1)).get j.2) (Word.liftFin (Word.weaken base t) M) tail
    (fun j => J (e j.1)) (fun j => (g j.1 j.2).answer) ((h.degree.weaken t).liftFin M) decoded
  exact merge (fun i => labels (H (e i))) (fun i => faithful (H (e i)))
    (fun i => (Centers.domain (H (e i))).member) (fun i => (Centers.domain (H (e i))).member_iff)
    B (h.degree.weaken t) (len.weaken t) placed

theorem execute_projected (rev : Bool) :
    Executable Γ (fun i => labels (H i)) (fun i =>
      projected (d i) (l i) (h.top i) (r i) (hu i) (hd i) (P i) (b i) (c i)
        (pos i) (x i) (y i) (one i) rev) := by
  cases rev
  · exact execute h v w hu hd pos x y one hx hy hb hn
  let _ : ∀ i, Finite (C i)ᵐᵒᵖ := fun _ => Finite.of_injective unop unop_injective
  have hf : Presented Γ (fun i => (P i).flip) b
      (fun i => (c i).map (opLinearEquiv (ZMod (p i)))) (fun i => labels (H i)) l :=
    ⟨h.display.flip,h.faithful,h.top,h.degree,h.labels,h.action⟩
  exact (execute hf v w hu hd pos x y (fun i j => congrArg op (one i j)) hx hy hb hn).reverse

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
