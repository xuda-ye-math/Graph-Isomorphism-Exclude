module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Moving
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.MovingCost
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Observed

@[expose] public section

/-!
# Dispatching the outcome of a moving pencil

The full branch keeps the relaxation for a center-by-center
continuation. The other branch issues the smaller jobs and returns
the non-full projection in the original labels.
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

open Double.Site.Prepared Module

section Single

variable {w : Site} (a : Part w) {u n : ℕ} {ρ : RightAction w.x.K (Fin u)}
    {o : Fin u} {t : Fin u → w.x.K} (ht : ∀ i, ρ.act o (t i) = i)
    {K T V : Type} [Field K] [Ring T] [Algebra K T] [AddCommGroup V] [Module K V]
    {B : Coefficients K (ρ.stabilizer o) T} {P : Anchor B V}
    {x y : Fin u → V} (z : Moving.Outcome (Chart.centered o t ht) P x y w.j.degree n w.j.p)
    (keep : a.q.goal ⊆ (Chart.centered o t ht).joint P.exactTest x y)
    (hn : n ≤ 2 ^ ((2*C+8015) * w.j.degree) * allowance w)
    (hu : u ≤ 2 ^ ((2*C+4) * w.j.degree))
    (hs : 0 < w.j.degree) (hc : 10*C+8017 ≤ c)
    (k : ∀ Q R, z = .proper Q R → Reduction.Result a c)

def movingResult : Reduction.Result a c :=
  match z with
  | .proper Q R => k Q R rfl
  | .cut _ hsCut W => .task (a.movingTask ht W keep hsCut hn hu hs hc)

theorem movingResult_proper {Q R} (e : z = .proper Q R) :
    a.movingResult ht z keep hn hu hs hc k = k Q R e := by
  subst z
  rfl

theorem movingResult_cut {Q strict W} (e : z = .cut Q strict W) :
    a.movingResult ht z keep hn hu hs hc k =
      .task (a.movingTask ht W keep strict hn hu hs hc) := by
  subst z
  rfl

private theorem proper_of_tag (h : z.IsProper) : ∃ Q R, z = .proper Q R := by
  cases z with
  | proper Q R => exact ⟨Q,R,rfl⟩
  | cut => contradiction

private theorem cut_of_tag (h : ¬z.IsProper) : ∃ Q strict W, z = .cut Q strict W := by
  cases z with
  | proper => exact (h True.intro).elim
  | cut Q strict W => exact ⟨Q,strict,W,rfl⟩

end Single

variable {α : Type} {Γ : Context α} {w : α → Site}
    {d : ∀ i, Displayed (w i).x} {f : entries.Steps c}
    (a : ∀ i, Part (w i))
    {u n : α → ℕ} {ρ : ∀ i, RightAction (w i).x.K (Fin (u i))}
    {o : ∀ i, Fin (u i)} {t : ∀ i, Fin (u i) → (w i).x.K}
    (ht : ∀ i j, (ρ i).act (o i) (t i j) = j)
    {K T V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (T i)] [∀ i, Algebra (K i) (T i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (T i)}
    {P : ∀ i, Anchor (B i) (V i)}
    {x y : ∀ i, Fin (u i) → V i}
    (z : ∀ i, Moving.Outcome (Chart.centered (o i) (t i) (ht i))
      (P i) (x i) (y i) (w i).j.degree (n i) (w i).j.p)
    (keep : ∀ i, (a i).q.goal ⊆
      (Chart.centered (o i) (t i) (ht i)).joint (P i).exactTest (x i) (y i))
    (hn : ∀ i, n i ≤ 2 ^ ((2*C+8015) * (w i).j.degree) * allowance (w i))
    (hu : ∀ i, u i ≤ 2 ^ ((2*C+4) * (w i).j.degree))
    (hs : ∀ i, 0 < (w i).j.degree) (hc : 10*C+8017 ≤ c)
    (k : ∀ i Q R, z i = .proper Q R → Reduction.Result (a i) c)

theorem movingDelivered {m : α → ℕ} [∀ i, Algebra (ZMod (w i).j.p) (K i)]
    [∀ i, Algebra (ZMod (w i).j.p) (T i)] [∀ i, IsScalarTower (ZMod (w i).j.p) (K i) (T i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (w i).j.p) (T i)}
    (v : Site.Input f Γ w d)
    (routes : Moving.Routes Γ (fun i => ordered (w i).x) (fun i => (w i).x.localList) ρ t)
    (obs : Moving.Observed Γ (fun i => ordered (w i).x)
      (fun i => (ordered (w i).x).comp ((ρ i).stabilizer (o i)).subtype) b z)
    (back : ∀ {β : Type} (e : β → α) (Q : ∀ i, Question (P (e i)))
      (R : ∀ i, Relaxation (Chart.centered (o (e i)) (t (e i)) (ht (e i)))
        (Q i) (x (e i)) (y (e i))) (he : ∀ i, z (e i) = .proper (Q i) (R i)),
      Moving.AtCenters (Γ.reindex e) (fun i => ordered (w (e i)).x)
        (fun i => b (e i)) R →
      Reduction.Delivered f (Γ.reindex e) (fun i => w (e i)) (fun i => a (e i))
        (fun i => k (e i) (Q i) (R i) (he i))) :
    Reduction.Delivered f Γ w a (fun i => (a i).movingResult (ht i) (z i) (keep i)
      (hn i) (hu i) (hs i) hc (k i)) := by
  let T := fun i => (z i).IsProper
  apply Reduction.Delivered.branch T obs.tag
  · let e := @Subtype.val α T
    choose Q R he using fun i : Subtype T => proper_of_tag (ht (e i)) (z (e i)) i.property
    apply (back e Q R he ((obs.reindex e).proper Q R he)).congr
    exact fun i => ((a (e i)).movingResult_proper (ht (e i)) (z (e i)) (keep (e i))
      (hn (e i)) (hu (e i)) (hs (e i)) hc (k (e i)) (he i)).symm
  let e := @Subtype.val α (fun i => ¬T i)
  choose Q strict W he using fun i : {i // ¬T i} => cut_of_tag (ht (e i)) (z (e i)) i.property
  have g : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact Reduction.Delivered.task _
    (fun i => (a (e i)).movingResult_cut (ht (e i)) (z (e i)) (keep (e i))
      (hn (e i)) (hu (e i)) (hs (e i)) hc (k (e i)) (he i))
    (movingHandles (fun i => a (e i)) (fun i => ht (e i)) W (fun i => keep (e i)) strict
      (fun i => hn (e i)) (fun i => hu (e i)) (fun i => hs (e i)) hc
      (v.reindex e) (routes.weaken g) ((obs.reindex e).cut Q strict W he))

end GI.RAM.Auxiliary.SingleExponential.Components.Part
