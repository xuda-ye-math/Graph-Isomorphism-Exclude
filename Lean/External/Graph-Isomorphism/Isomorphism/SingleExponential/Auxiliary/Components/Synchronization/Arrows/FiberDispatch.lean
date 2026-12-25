module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.RadicalRead
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Program

@[expose] public section

/-!
# Combining the two kinds of fiber comparison

A constructor sees only its own fiber. Replacing the description of
the solution set by the parent row test leaves the comparison input,
the two correction algebras and the basis orders unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

abbrev PencilProgram :=
  ∀ {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    {i : (vertex q.P q.R d).Center} {N : Subgroup G} {k : ℕ} (T : Fiber A i N k)
    (l : List N) (τ : G) (_fix : N ≤ fieldStab (vertex q.P q.R d).motion i)
    (_hl : listGroup l = ⊤) (_hk : 0 < k)
    (_bound : k ≤ 2 ^ (9 * Fintype.card X + 1)) (B : Pencils A (Fintype.card X)),
    Request q N l (T.goals (.pencil B) τ) A.size

def PencilProgram.Renders (pencil : PencilProgram) : Prop :=
  ∀ {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    (q : ∀ i, Comparison (p i) (G i) (X i) (W i)) {d : Hand}
    (A : ∀ i, (q i).DemandAt d)
    {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ} (T : ∀ i, Fiber (A i) (c i) (N i) (k i))
    (l : ∀ i, List (N i)) (τ : ∀ i, G i)
    (fix : ∀ i, N i ≤ fieldStab (vertex (q i).P (q i).R d).motion (c i))
    (hl : ∀ i, listGroup (l i) = ⊤) (hk : ∀ i, 0 < k i)
    (bound : ∀ i, k i ≤ 2 ^ (9 * Fintype.card (X i) + 1))
    (B : ∀ i, Pencils (A i) (Fintype.card (X i))),
    Visible Γ q d A (fun i => Relaxation.pencil (B i)) →
    FiberRead Γ q d A c N k T →
    Num Γ (fun i => Fintype.card (X i)) →
    PermList Γ (fun i => (l i).map ((q i).u.comp (N i).subtype)) →
    Scan.Table Γ (fun i => (q i).u (τ i)) →
    Double.Read Γ (fun i =>
      (pencil (q i) (A i) (T i) (l i) (τ i) (fix i) (hl i) (hk i) (bound i) (B i)).job)

variable (pencil : PencilProgram)

section

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    {i : (vertex q.P q.R d).Center} {N : Subgroup G} {k : ℕ} (T : Fiber A i N k)
    (l : List N) (τ : G) (fix : N ≤ fieldStab (vertex q.P q.R d).motion i)
    (hl : listGroup l = ⊤) (hk : 0 < k)
    (bound : k ≤ 2 ^ (9 * Fintype.card X + 1))

def fiberRequest (v : Relaxation A (Fintype.card X)) :
    Request q N l (T.goals v τ) A.size :=
  match v with
  | .radical hn hp => radicalRequest q A T l τ fix hl hk bound hn hp
  | .pencil B => pencil q A T l τ fix hl hk bound B

end

section

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {q : Comparison p G X W} {d : Hand} {A : q.DemandAt d}
    (B : Tree.ThinFailure A q.gens (Fintype.card X) largeLevelC)
    (i : B.F.deck.Index) (N : Subgroup G) (τ : G) (h : N ≤ B.F.deck.action.stabilizer i)

omit [DecidableEq G] in
theorem fiber_goals : (B.F.fiber i N h).goals B.v τ = branchSet (q := q) B i N τ := by
  ext g
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun z hz => ?_⟩
    obtain ⟨j, rfl⟩ := (B.F.mem_fiber i N h z).mp hz
    exact ha j
  · rintro ⟨a, ha⟩
    exact ⟨a, fun j => ha _ ((B.F.mem_fiber i N h _).mpr ⟨j, rfl⟩)⟩

def fromFiber {l : List N} (r : Request q N l ((B.F.fiber i N h).goals B.v τ) B.F.child.size) :
    Request q N l (branchSet (q := q) B i N τ) A.size :=
  { r with
    solutions := r.solutions.trans (fiber_goals B i N τ h)
    width := r.width.trans_eq (congrArg (_ * ·) B.F.size) }

end

def fromPencil : BranchProgram :=
  fun q _ _ B i _ N l τ h fix hl _ =>
    fromFiber (q := q) B i N τ h
      (fiberRequest pencil q B.F.child (B.F.fiber i N h) l τ fix hl B.F.k_pos
        (children_bound B.F.width) B.v)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
