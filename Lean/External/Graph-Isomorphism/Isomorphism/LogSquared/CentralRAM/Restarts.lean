module

public import Isomorphism.LogSquared.CentralRAM.Interrupt

@[expose] public section

/-! # Strict interruptions compose in the original numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)
variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} (h : ScanInput Γ v)
    (C : ∀ i, (v i).M.Restriction)
    (w : Recorded Γ (fun i => (v i).u) C)
include h

include w in
theorem update :
    Recorded Γ (fun i => (v i).u) (fun i => progress main r (v i) (C i)) := by
  let A := fun i => interrupt main r (part (v i) (C i))
  have t := signal main r (partialInput h C w)
  apply Recorded.read
  apply cases_word (noChild (M := fun i => (C i).child)
    (u := fun i => (v i).u.comp (C i).embed) A t)
  · apply (w.write.reindex Subtype.val).congr
    intro i
    have e := i.property
    unfold A at e
    simp only [progress,e,Function.comp_apply]
  let f := @Subtype.val α (fun i => A i ≠ none)
  have active (i : {i // A i ≠ none}) : ∃ B, A (f i) = some B :=
    Option.ne_none_iff_exists'.mp i.property
  choose B hb using active
  have s : Word (Γ.reindex f)
      (fun i => record ((v (f i)).u.comp (C (f i)).embed) (B i).toRestriction) := by
    apply (strip (t.reindex f)).congr
    intro i
    change (report _ (A (f i))).drop 1 = _
    rw [hb]
    rfl
  have t' := Recorded.comp (h.data.reindex f)
    (w.pull (Δ := Γ.reindex f) f id (fun _ _ => rfl))
    (Recorded.read (r := fun i => (B i).toRestriction) s)
  apply t'.write.congr
  intro i
  have e := hb i
  unfold A at e
  dsimp only [progress,f] at e ⊢
  rw [e]

theorem scanProjection :
    Recorded Γ (fun i => (v i).u) (fun i => last main r (v i)) := by
  let q := fun i n => (progress main r (v i))^[n] (start (v i))
  let a := fun i n => record (v i).u (q i n)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => a z.1 z.2)
  have hd := ScanInput.change h (Δ := Δ) Prod.fst some (fun _ _ => rfl)
  have old : Recorded Δ (M := fun z => (v z.1).M) (fun z => (v z.1).u)
      (fun z => q z.1 z.2) := Recorded.read (Word.input Δ none)
  have go : Word Δ (fun i => a i.1 (i.2+1)) := by
    apply (update main r hd (fun z => q z.1 z.2) old).write.congr
    intro i
    simp only [a,q,Function.iterate_succ_apply']
  have initial := (Recorded.start h.data (fun i => (v i).hs) (fun i => (v i).hn)).write
  exact Recorded.read (Word.iterate (v := a) initial h.data.dimension go
    (bound_num h.data) (fun i n _ => record_bound (v i).u (v i).view (q i n)))

end Survey

end GI.LogSquared.CentralRAM
end
