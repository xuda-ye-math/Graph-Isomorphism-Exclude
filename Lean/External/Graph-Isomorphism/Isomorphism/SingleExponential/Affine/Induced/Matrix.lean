module

public import Isomorphism.Quartic.Affine.Induced.Matrix
public import GIMachine.Quartic.Affine.Induced.Projected
public import GIMachine.Quartic.Affine.Induced.Wire
public import GIMachine.Quartic.Affine.Seed.Assignment
public import GIMachine.First.Restrict.Assemble
public import GIReduce.Vector.Affine.Induced.Quartic.Grid
public import Isomorphism.Quartic.Affine.Merged.Result

@[expose] public section

/-!
# Ordered independent assignments for the induced action

For each ordered row pair we project the local image answer onto
the packed permutation domain. The resulting matrix is fed to the
greedy assignment routine in the original row order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.Position.Batches
open GI.RAM.Quartic GI.Tables

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {a R : α → ℕ} {C : ∀ i, (M i).Chain (a i) (R i)}

variable (A : Frame.Images) (solve : Merged.VisibleAt A (fun n => 2^n))
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i)) (k : ChainData Γ u C)
    (y z : ∀ i, (M i).V)
    (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i)))
    (hz : Word Γ (fun i => Elimination.row (M i).coords.tests (z i)))
    {b : α → ℕ} (hb : Num Γ b)
    (hi : ∀ i, (C i).packed.packet.cover.index ≤ b i)
    (hf : ∀ i, 2^(C i).packed.packet.cover.count ≤ b i)

include solve h v k hy hz hb hi hf

theorem singleExponentialCell (j l : ∀ i, (C i).last.Row) (hj : Num Γ (fun i => (j i).val))
    (hl : Num Γ (fun i => (l i).val)) :
    Word Γ (fun i => Meet.tag (A.cell (C i) (y i) (z i) (j i) (l i))) := by
  let child := fun i => (v i).child (C i).last
  have hw := Merged.compute A (bound := fun n => 2^n) solve k.recorded.child child k.packed.cover
    (fun i => (C i).last.row (y i) (j i)) (fun i => (C i).last.row (z i) (l i))
    (row h v k.recorded j hj y hy) (row h v k.recorded l hl z hz) hb hi hf
  exact projected k.recorded.child child (fun i => (C i).packed.map) k.packed.size
    k.packed.maps (fun i => A.localAnswer (C i) (y i) (z i) (j i) (l i)) hw

theorem singleExponentialMatrix :
    Word Γ (fun i => Seed.matrix (Short.ambient (C i).packed.size)
      (A.grid (C i) (y i) (z i))) := by
  let q := fun i => (C i).last.reps.length
  let t := fun s : Σ i, Fin (q i) => q s.1
  have hq := count h v k.recorded
  have entries := singleExponentialCell A solve ((h.liftFin q).liftFin t) (fun s => v s.1.1)
    ((k.liftFin q).liftFin t) (fun s => y s.1.1) (fun s => z s.1.1)
    ((hy.liftFin q).liftFin t) ((hz.liftFin q).liftFin t) ((hb.liftFin q).liftFin t)
    (fun s => hi s.1.1) (fun s => hf s.1.1) (fun s => s.1.2) Sigma.snd
    ((Num.finIndex Γ q).liftFin t) (Num.finIndex (Γ.bindFin q) t)
  unfold Seed.matrix Packet.matrixCodec
  apply Restrict.vector_word hq
  apply Restrict.vector_word (hq.liftFin q)
  apply entries.congr
  intro s
  change Meet.tag (A.cell (C s.1.1) (y s.1.1) (z s.1.1) s.1.2 s.2) =
    Meet.tag ((A.cell (C s.1.1) (y s.1.1) (z s.1.1) s.1.2 s.2).map
    (GeneratorCoset.project (MonoidHom.id _)))
  cases A.cell (C s.1.1) (y s.1.1) (z s.1.1) s.1.2 s.2 with
  | none => rfl
  | some w =>
    rw [Option.map_some]
    cases w
    simp [GeneratorCoset.project]

theorem singleExponentialAllowed :
    Word Γ (fun i => Meet.tag (A.allowed (C i) (y i) (z i))) := by
  have comps := Seed.independent_word (fun i => Short.ambient (C i).packed.size)
    (fun i => A.grid (C i) (y i) (z i)) k.packed.size (count h v k.recorded)
    (singleExponentialMatrix A solve h v k y z hy hz hb hi hf)
  apply comps.congr
  intro j
  apply congrArg Meet.tag
  unfold Seed.independent Frame.Images.allowed
  split
  next h₁ =>
    split
    · rfl
    next _ h₂ => cases h₁.symm.trans h₂
  next σ h₁ =>
    split
    next h₂ => cases h₁.symm.trans h₂
    next τ h₂ =>
      obtain rfl := Option.some.inj (h₁.symm.trans h₂)
      rfl

end GI.RAM.First.Quartic.Inflation.Affine.Induced
