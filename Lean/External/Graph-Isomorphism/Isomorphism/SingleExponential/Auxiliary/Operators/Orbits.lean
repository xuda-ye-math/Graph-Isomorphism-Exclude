module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Queries
public import Isomorphism.SingleExponential.Auxiliary.Operators.Decision
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-!
# Computing a cell by its source orbit

Sift the stabilizer by evaluating a single matrix and comparing the
resulting vector with the source. Test one representative per orbit
image. The accepted answers use the same bounded merge as a split.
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

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {H : ∀ i, Subgroup (f i).K} {l : ∀ i, List (H i)}
variable {p n m u : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Finite (V i)] [∀ i, Finite (C i)]
    {B : ∀ i, Coefficients (K i) (H i) (C i)}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Presented Γ P b c (fun i => labels (H i)) l)


section

variable (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (one : ∀ i, (P i).read (x i) = 1) (two : ∀ i, (P i).read (y i) = 1)

include h hx

omit [∀ i, Finite (V i)] [∀ i, Finite (C i)] in
theorem sourceMatches :
    Seed.Matches Γ (fun i => cosets ((P i).ρ.action.stabilizer (x i)))
      (fun _ => QuotientGroup.mk 1) (fun i => labels (H i)) := by
  intro β Δ e r hr g t a z
  let j : Inclusion Γ Δ e := ⟨r,hr⟩
  let v := h.weaken j
  have table : Scan.Table Δ (fun i => labels (H (e i)) (g i * (t i)⁻¹)) :=
    Word.congr (a.mul (z.inv v.degree) v.degree) fun i => by simp only [map_mul,map_inv]
  have act := v.atLabel (fun i => g i * (t i)⁻¹) table
  have moved := v.display.read.source.eval _ act _ (hx.weaken j)
  apply (Affine.Principal.equal_num moved (hx.weaken j)).congr
  intro i
  have inj : Function.Injective (vector (b (e i))) :=
    Codec.nat.list.injective.comp (Affine.values_injective (axes _))
  apply congrArg bit
  rw [inj.eq_iff,cosets_iff]
  rfl

include hy one two

theorem directPass (g : ∀ i, H i) (hg : Scan.Table Γ (fun i => labels (H i) (g i))) :
    Num Γ (fun i => bit (g i ∈ (P i).exactTest.solutions (x i) (y i))) :=
  passes (fun i => (P i).direct (b i) (c i) (x i) (y i) (one i) (two i) (g i))
    (h.display.direct x y g hx (h.shift y hy g hg) one two)

theorem solvedCell [∀ i, Finite (q i).G] {N : α → ℕ} (hn : Num Γ N)
    (bound : ∀ i, ((P i).ρ.action.stabilizer (x i)).index ≤ N i) :
    Word Γ (fun i => Solvable.reply (labels (H i))
      (Centers.directCell (P i) (l i) (h.top i) (x i) (y i) (N i) (bound i)
        (Centers.domain (H i)).member (Centers.domain (H i)).member_iff).answer) := by
  let z := fun i => Centers.packet (P i) (l i) (h.top i) (x i) (N i) (bound i)
  let a := fun i => (z i).tails
  let m := fun i => (a i).length
  let S := fun i => (P i).exactTest.solutions (x i) (y i)
  have reps : PermList Γ (fun i => (a i).map (labels (H i))) :=
    Solvable.Selection.tails_word _ _ l (fun i => Centers.fixes (P i) (x i))
      (fun i => Centers.fixes_iff (P i) (x i)) h.degree hn h.labels bound (sourceMatches h x hx)
  have base : PermList Γ (fun i => (z i).gens.map (labels (H i))) :=
    Solvable.Selection.small_word _ _ l (fun i => Centers.fixes (P i) (x i))
      (fun i => Centers.fixes_iff (P i) (x i)) h.degree hn h.labels bound (sourceMatches h x hx)
  let g := fun j : Σ i, Fin (m i) => (a j.1).get j.2
  have tail := Atom.Probe.entries (l := a) (f := fun i => labels (H i)) reps h.degree
  have ok := directPass (h.liftFin m) (fun j => x j.1) (fun j => y j.1)
    (hx.liftFin m) (hy.liftFin m) (fun j => one j.1) (fun j => two j.1) g tail
  have placed := constant (fun j : Σ i, Fin (m i) => labels (H j.1)) (fun j => (z j.1).gens)
    g (Word.liftFin base m) tail (fun j => S j.1) ok
  exact merge (fun i => labels (H i)) h.faithful (fun i => (Centers.domain (H i)).member)
    (fun i => (Centers.domain (H i)).member_iff)
    (fun i (j : Fin (m i)) => Centers.constant (z i).gens (S i) ((a i).get j)) h.degree
    (Atom.Probe.count (l := a) (f := fun i => labels (H i)) reps) placed

end

variable (x y : ∀ i, Fin (u i) → V i)
    (one : ∀ i j, (P i).read (x i j) = 1) (two : ∀ i j, (P i).read (y i j) = 1)
    (hx : Indexed Γ (fun i j => vector (b i) (x i j)))
    (hy : Indexed Γ (fun i j => vector (b i) (y i j)))
    (hb : Num Γ (fun i => 2 ^ (q i).degree)) (hn : Num Γ u)

include h hx hy one two hb hn in
theorem execute_direct
    (bound : ∀ i j, ((P i).ρ.action.stabilizer (x i j)).index ≤ limit (q i).degree (u i)) :
    Executable Γ (fun i => labels (H i))
      (fun i => directQueries (l i) (h.top i) (P i) (x i) (y i) (bound i) (n i) (p i)) := by
  refine ⟨Num.const _ 0,?_,?_⟩
  · intro β Δ e t a z ha hz r hr
    have empty (m : β → ℕ) : Num Δ m :=
      (Num.const Δ 0).congr fun i => Fin.elim0 (r i)
    exact ⟨Double.Display.read ⟨empty _,empty _,
      (Word.const Δ []).congr fun i => Fin.elim0 (r i)⟩,empty _,empty _⟩
  intro β Δ e t a z ha hz g hg
  let _ : ∀ i, Finite (q (e i)).G := fun i => (q (e i)).D.finite
  exact solvedCell (h.weaken t) (fun i => x (e i) (a i)) (fun i => y (e i) (z i))
    (hx.get t a ha) (hy.get t z hz) (fun i => one (e i) (a i)) (fun i => two (e i) (z i))
    ((cap 4 3 hb hn).weaken t) (fun i => bound (e i) (a i))

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
