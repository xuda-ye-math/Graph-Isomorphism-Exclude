module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.MovingBatch

@[expose] public section

/-!
# Executing a moving-center cut

Splitting the request index twice gives the two positions and the
tail. Conversely, the same row-major index reads a reply from the
archive. This also covers zero requests without a separate scan.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Operators
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double Adaptive First.Quartic.Inflation Affine.Mixed AnchorRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {c C : ℕ}

variable {α : Type} {Γ : Context α} {w : α → Site}
    {d : ∀ i, Displayed (w i).x} {f : entries.Steps c}
    (a : ∀ i, Part (w i))
    {u n : α → ℕ} {ρ : ∀ i, RightAction (w i).x.K (Fin (u i))}
    {o : ∀ i, Fin (u i)} {t : ∀ i, Fin (u i) → (w i).x.K}
    (ht : ∀ i j, (ρ i).act (o i) (t i j) = j)
    {K T V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (T i)] [∀ i, Algebra (K i) (T i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (T i)}
    {P : ∀ i, Anchor (B i) (V i)} {Q : ∀ i, Question (P i)}
    {x y : ∀ i, Fin (u i) → V i}
    (W : ∀ i, Moving.Queries (Q i) (x i) (y i) (w i).j.degree (n i) (w i).j.p)
    (keep : ∀ i, (a i).q.goal ⊆
      (Chart.centered (o i) (t i) (ht i)).joint (P i).exactTest (x i) (y i))
    (strict : ∀ i, (Chart.centered (o i) (t i) (ht i)).joint (Q i) (x i) (y i) ≠ Set.univ)
    (hn : ∀ i, n i ≤ 2 ^ ((2*C+8015) * (w i).j.degree) * allowance (w i))
    (hu : ∀ i, u i ≤ 2 ^ ((2*C+4) * (w i).j.degree))
    (hs : ∀ i, 0 < (w i).j.degree) (hc : 10*C+8017 ≤ c)

theorem movingHandles (v : Site.Input f Γ w d)
    (routes : Moving.Routes Γ (fun i => ordered (w i).x) (fun i => (w i).x.localList) ρ t)
    (exec : Moving.Executable Γ
      (fun i => (ordered (w i).x).comp ((ρ i).stabilizer (o i)).subtype) W) :
    Site.Handles f Γ w (fun i => (a i).movingTask (ht i) (W i) (keep i) (strict i)
      (hn i) (hu i) (hs i) hc) := by
  apply FreshRequests.handles a (fun i => Moves.requests (W i) (hn i) (hu i) (hs i) hc)
    (fun i => Moves.finish (a i) (ht i) (W i) (keep i) (strict i)) v
  · refine ⟨(routes.count.mul routes.count).mul exec.count,?_⟩
    intro β Δ e g k hk
    have b := exec.count.weaken g
    have m := routes.count.weaken g
    have pair := Atom.Prime.divide hk b
    have tail := (hk.sub (b.mul pair)).congr fun _ => Nat.mod_eq_sub_mul_div.symm
    have left := Atom.Prime.divide pair m
    have right := (pair.sub (m.mul left)).congr fun _ => Nat.mod_eq_sub_mul_div.symm
    let l := fun i => (Moves.number (u (e i)) (W (e i)).count).symm (k i)
    exact exec.submit g (fun i => (l i).1.1) (fun i => (l i).1.2) left right
      (fun i => (l i).2) tail
  intro β e r log
  have z : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have ret : Moving.Returned (Γ.reindex e) (fun i => W (e i))
      (fun i => Moves.unpack (W (e i)) (r i)) := by
    constructor
    intro γ Δ j g l m hl hm k hk
    have size := (routes.count.weaken z).weaken g
    have b := (exec.count.weaken z).weaken g
    have index := hk.add (b.mul (hm.add (size.mul hl)))
    apply (log.get g (fun i =>
      Moves.number (u (e (j i))) (W (e (j i))).count ((l i,m i),k i)) index).congr
    exact fun i => (Moves.output (W (e (j i))) (r (j i)) (l i) (m i) (k i)).symm
  exact Moving.restore (routes.weaken z) (fun i => ht (e i))
    (exec.weaken z) ret SmallTable.solver (fun i => strict (e i))

end GI.RAM.Auxiliary.SingleExponential.Components.Part
