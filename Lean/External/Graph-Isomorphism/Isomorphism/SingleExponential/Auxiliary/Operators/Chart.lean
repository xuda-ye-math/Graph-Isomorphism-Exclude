module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Checks

@[expose] public section

/-!
# Producing checks in a common chart

Recover each pullback by applying the inverse vector action to
the product of the identity-bearing source and a coefficient basis
vector. This works even when the scalar field moves.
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
    {π : ∀ i, G i →* Perm (s i)} {L : ∀ i, List (G i)}
    {ρ : ∀ i, RightAction (G i) (Fin (u i))} {t : ∀ i, Fin (u i) → G i}
    {o : ∀ i, Fin (u i)} {l : ∀ i, List ((ρ i).stabilizer (o i))}
variable {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Finite (V i)] [∀ i, Finite (C i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (C i)}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Presented Γ P b c (fun i => (π i).comp ((ρ i).stabilizer (o i)).subtype) l)

include h

omit [∀ i, Finite (V i)] [∀ i, Finite (C i)] in
theorem pullWord (v : ∀ i, V i) (hv : Word Γ (fun i => vector (b i) (v i)))
    (one : ∀ i, (P i).read (v i) = 1) (g : ∀ i, (ρ i).stabilizer (o i))
    (hg : Scan.Table Γ (fun i => π i (g i).val)) :
    Map Γ c c (fun i => pull (B i) (p i) (g i)) := by
  have s := h.display.read.target
  refine ⟨s,s,s.collect _ _ ?_⟩
  have z := ((h.display.point v hv).liftFin m).atBasis Sigma.snd (Num.finIndex Γ m)
  have w := (h.liftFin m).shift _ z (fun j => g j.1) (Word.liftFin hg m)
  apply ((h.display.read.liftFin m).apply _ w).congr
  intro j
  change vector (c j.1) ((P j.1).read ((P j.1).ρ.act (g j.1)⁻¹
    ((P j.1).right (v j.1) (c j.1 j.2)))) = _
  rw [Anchor.read_act,inv_inv,Anchor.read_right,one,one_mul]
  rfl

variable (r : Routes Γ π L ρ t) (ht : ∀ i j, (ρ i).act (o i) (t i j) = j)
variable (x y : ∀ i, Fin (u i) → V i)
    (one : ∀ i j, (P i).read (x i j) = 1) (two : ∀ i j, (P i).read (y i j) = 1)
    (hx : Indexed Γ (fun i j => vector (b i) (x i j)))
    (hy : Indexed Γ (fun i j => vector (b i) (y i j)))

include r hx hy one

include two in
theorem exactChecks :
    Checks (A := fun i => Chart.centered (o i) (t i) (ht i))
      (Q := fun i => (P i).exactTest) (x := x) (y := y) Γ π c
      (fun i a g => (P i).direct (b i) (c i) (x i a) (x i ((ρ i).act a g)) (one i a)
        (one i _) ((Chart.centered (o i) (t i) (ht i)).label a g))
      (fun i a => (P i).direct (b i) (c i) (x i a) (y i a) (one i a) (two i a) 1) := by
  refine ⟨h.display.algebra,?_,⟨?_⟩,?_⟩
  · intro β Δ e f a ha
    exact (h.weaken f).exactKernel _ (hx.get f a ha) (fun i => one (e i) (a i))
  · intro β Δ e f a ha
    exact (h.weaken f).direct _ _ (hx.get f a ha) (hy.get f a ha)
      (fun i => one (e i) (a i)) (fun i => two (e i) (a i)) (fun _ => 1)
      (Word.congr (Scan.Table.identity (h.degree.weaken f)) fun i => by simp only [map_one])
  intro β Δ e f a ha g hg
  let j := fun i => (ρ (e i)).act (a i) (g i)
  let u := fun i => (Chart.centered (o (e i)) (t (e i)) (ht (e i))).label (a i) (g i)
  have hj := (r.weaken f).moved a ha g hg
  have hu := (r.weaken f).label (fun i => ht (e i)) a ha g hg
  have z := hx.get f a ha
  exact ⟨(h.weaken f).direct _ _ z (hx.get f j hj)
    (fun i => one (e i) (a i)) (fun i => one (e i) (j i)) u hu,
    pullWord (h.weaken f) _ z (fun i => one (e i) (a i)) u hu⟩

variable {J : ∀ i, Subgroup ((ρ i).stabilizer (o i))} [∀ i, (J i).Normal]
    (w : ∀ i, J i ≤ (B i).σ.ker) (v : ∀ i, List (J i))
    (top : ∀ i, listGroup (v i) = ⊤)
    (hv : PermList Γ (fun i => (v i).map
      (((π i).comp ((ρ i).stabilizer (o i)).subtype).comp (J i).subtype))) (rev : Bool)

include top hv in
theorem projectedChecks :
    Checks (A := fun i => Chart.centered (o i) (t i) (ht i))
      (Q := fun i => (P i).projected (w i) rev) (x := x) (y := y) Γ π c
      (fun i a g => (P i).projectedReply (b i) (c i) (w i) (v i) (top i) (x i a)
        (x i ((ρ i).act a g)) (one i a) ((Chart.centered (o i) (t i) (ht i)).label a g) rev)
      (fun i a => (P i).projectedReply (b i) (c i) (w i) (v i) (top i)
        (x i a) (y i a) (one i a) 1 rev) := by
  refine ⟨h.display.algebra,?_,⟨?_⟩,?_⟩
  · intro β Δ e f a ha
    exact (h.display.weaken f).projection _ (hx.get f a ha) (fun i => w (e i))
      (fun i => v (e i)) (fun i => top (e i)) ((h.rows w v hv).weaken f) rev
  · intro β Δ e f a ha
    exact (h.weaken f).reply (fun i => w (e i)) (fun i => v (e i)) (fun i => top (e i))
      (Word.weaken hv f) _ _ (hx.get f a ha) (hy.get f a ha) (fun i => one (e i) (a i))
      rev (fun _ => 1)
      (Word.congr (Scan.Table.identity (h.degree.weaken f)) fun i => by simp only [map_one])
  intro β Δ e f a ha g hg
  let j := fun i => (ρ (e i)).act (a i) (g i)
  let u := fun i => (Chart.centered (o (e i)) (t (e i)) (ht (e i))).label (a i) (g i)
  have hj := (r.weaken f).moved a ha g hg
  have hu := (r.weaken f).label (fun i => ht (e i)) a ha g hg
  have z := hx.get f a ha
  exact ⟨(h.weaken f).reply (fun i => w (e i)) (fun i => v (e i)) (fun i => top (e i))
    (Word.weaken hv f) _ _ z (hx.get f j hj) (fun i => one (e i) (a i)) rev u hu,
    pullWord (h.weaken f) _ z (fun i => one (e i) (a i)) u hu⟩

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
