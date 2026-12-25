module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.FiberDispatch

@[expose] public section

/-!
# Physical dispatch on a displayed fiber

The branch tag is a bit of the displayed relaxation. Only the chosen
comparison payload is built, and both cases keep the original label
order and alphabet.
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

section

variable {p s : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W]
    [Algebra (ZMod p) W] [Finite W] {P R : Family (ZMod p) G W} {x y : W}
    {d : Hand} {A : Demand P R x y d} (v : Relaxation A s)

private theorem taggedRadical (h : tag v = 0) :
    ∃ hn hp, v = .radical hn hp := by
  cases v with
  | radical hn hp => exact ⟨hn, hp, rfl⟩
  | pencil => exact False.elim (Nat.noConfusion h)

private theorem taggedPencil (h : ¬tag v = 0) :
    ∃ B, v = .pencil B := by
  cases v with
  | radical => exact False.elim (h rfl)
  | pencil B => exact ⟨B, rfl⟩

end

variable (pencil : PencilProgram) (hp : pencil.Renders)
include hp

section

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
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
    (v : ∀ i, Relaxation (A i) (Fintype.card (X i)))
    (u : Visible Γ q d A v) (f : FiberRead Γ q d A c N k T)
    (hd : Num Γ (fun i => Fintype.card (X i)))
    (hg : PermList Γ (fun i => (l i).map ((q i).u.comp (N i).subtype)))
    (ht : Scan.Table Γ (fun i => (q i).u (τ i)))

include f hd hg ht

omit hp in
private theorem radPayload (h : ∀ i, tag (v i) = 0) (w : Listed Γ q d A) :
    Word Γ (fun i => (fiberRequest pencil (q i) (A i) (T i) (l i) (τ i)
      (fix i) (hl i) (hk i) (bound i) (v i)).job.payload) := by
  choose hn hproper e using fun i => taggedRadical (v i) (h i)
  have ev : v = fun i => .radical (hn i) (hproper i) := funext e
  subst v
  exact (radicalRead q A T l τ fix hl hk bound hn hproper w f hd hg ht).payload

include u in
private theorem penPayload (h : ∀ i, ¬tag (v i) = 0) :
    Word Γ (fun i => (fiberRequest pencil (q i) (A i) (T i) (l i) (τ i)
      (fix i) (hl i) (hk i) (bound i) (v i)).job.payload) := by
  choose B e using fun i => taggedPencil (v i) (h i)
  have ev : v = fun i => .pencil (B i) := funext e
  subst v
  exact (hp q A T l τ fix hl hk bound B u f hd hg ht).payload

include u in
theorem fiberPayload :
    Word Γ (fun i => (fiberRequest pencil (q i) (A i) (T i) (l i) (τ i)
      (fix i) (hl i) (hk i) (bound i) (v i)).job.payload) := by
  let P := fun i => tag (v i) = 0
  apply cases_word (P := P) (bit_isZero u.branch)
  · let e := @Subtype.val α P
    have w : Inclusion Γ (Γ.reindex e) e := ⟨id, fun _ _ => rfl⟩
    exact radPayload pencil (fun i => q (e i)) (fun i => A (e i))
      (fun i => T (e i)) (fun i => l (e i)) (fun i => τ (e i))
      (fun i => fix (e i)) (fun i => hl (e i)) (fun i => hk (e i)) (fun i => bound (e i))
      (fun i => v (e i)) (f.weaken w) (hd.reindex e) (hg.reindex e) (ht.reindex e)
      (fun i => i.property) (u.source.reindex e)
  · let e := @Subtype.val α fun i => ¬P i
    have w : Inclusion Γ (Γ.reindex e) e := ⟨id, fun _ _ => rfl⟩
    exact penPayload pencil hp (fun i => q (e i)) (fun i => A (e i))
      (fun i => T (e i)) (fun i => l (e i)) (fun i => τ (e i))
      (fun i => fix (e i)) (fun i => hl (e i)) (fun i => hk (e i)) (fun i => bound (e i))
      (fun i => v (e i)) (u.weaken w) (f.weaken w) (hd.reindex e) (hg.reindex e) (ht.reindex e)
      (fun i => i.property)

end

theorem fromPencil_renders : BranchProgram.Renders (fromPencil pencil) := by
  intro α Γ p _ G X W _ _ _ _ _ _ _ q d A B j t N l τ h fix hl hm u D P hd hb hj ht hg hw
  have f := failedFiber (q := q) (fun i => (B i).F) j N h u.source P hj
  have m := fiberPayload pencil hp q (fun i => (B i).F.child)
    (fun i => (B i).F.fiber (j i) (N i) (h i)) l τ fix hl
    (fun i => (B i).F.k_pos) (fun i => children_bound (B i).F.width)
    (fun i => (B i).v) u f hd hg hw
  exact Double.Display.read ⟨hd, hb, m⟩

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
