module

public import Isomorphism.LogSquared.FrameRAM.CoreContain

@[expose] public section

/-! # Compute an invariant normal subgroup between the perfect join and the stabilizer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I}

open Support

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
variable {ys : ∀ i, List (a i).Y} (J : ∀ i, Subgroup (a i).H)
    (s : ∀ i, List (J i)) {k : α → ℕ} (span : SpanRead Γ a l k) (hk : ∀ i, k i = 4*(a i).z.t)
    (hs : ∀ i, listGroup (s i) = ⊤)
    (xs : PermList Γ (fun i => (s i).map ((a i).repr (J i))))
    (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (L : ∀ i, Subgroup (J i)) (hl : ∀ i, (a i).nucleus (J i) ≤ L i)
    (test : RowScan.Test (fun i => (a i).repr (J i)) L Γ)

include h p span hk hs xs hl test

theorem Entry.buildCore :
    ∃ w : ∀ i, List (J i), PermList Γ (fun i => (w i).map ((a i).repr (J i))) ∧
      (∀ i, (listGroup (w i)).Normal) ∧ (∀ i, listGroup (w i) ≤ L i) ∧
      (∀ i, (a i).nucleus (J i) ≤ listGroup (w i)) := by
  let _ : ∀ i, Finite (J i) := fun i => Finite.of_injective _ ((a i).repr_inj (J i))
  let d := fun i => (a i).silentRows (J i) (ys i) (s i)
  have hd := fun i => (a i).silent_eq (J i) (ys i) (s i) (p.full i) (hs i)
  have xd := p.rows h.degree J s xs
  obtain ⟨b,scale,cap⟩ := span.room
  let B := fun i => atRow (l i) (k i)
  let t := fun i j => (a i).block (J i) (l i) (d i) (B i j)
  have et : ∀ i j, listGroup (t i j) =
      supported ((a i).projection (J i)) ((a i).symbols (J i)) (B i j) :=
    fun i j => (a i).block_eq _ _ _ _ (h.full i) (hd i)
  have sm : ∀ i j, Nat.card (listGroup (t i j)) ≤ b i := by
    intro i j
    rw [et]
    refine (local_bound _ _ _ (hk i) _ j).trans (le_trans ?_ (cap i))
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have nt : ∀ i j, (listGroup (t i j)).Normal := by
    intro i j
    rw [et]
    infer_instance
  let w := fun i => LocalCore.gather (b i) (L i) (t i)
  have xw := LocalCore.gatherList (fun i => (a i).repr (J i))
    (fun i => (a i).repr_inj (J i)) h.degree s scale xs hs L test
    t span.rows (by
      intro β Δ e inc j hj
      exact (h.pull inc).blockList (fun i => J (e i)) (fun i => d (e i))
        (fun i => B (e i) (j i)) ((h.pull inc).mask (span.pull inc) j hj) (Word.weaken xd inc)) sm nt
  refine ⟨w,xw,fun i => LocalCore.normal _ _ _ (sm i) (nt i),?_,?_⟩
  · intro i
    unfold w
    rw [LocalCore.gather_eq _ _ _ (sm i)]
    exact iSup_le fun j => inf_le_right.trans (L i).normalCore_le
  intro i
  unfold w
  rw [LocalCore.gather_eq _ _ _ (sm i)]
  simp_rw [et]
  exact belowPieces _ _ _ _ (hk i) (h.full i) _ (hl i)

end Node

end GI.LogSquared.FrameRAM
end
