module

public import Isomorphism.LogSquared.FrameRAM.SupportRows

@[expose] public section

/-! # Compute a gap subgroup from a passive kernel and its perfect join -/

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

abbrev nucleus (v : Node) (J : Subgroup v.H) :=
  Passive.join (v.names J) (v.projection J).ker v.z.t

variable (J : ∀ i, Subgroup (a i).H) (s d w : ∀ i, List (J i))
    {k : α → ℕ} (span : SpanRead Γ a l k) (hk : ∀ i, k i = 4*(a i).z.t)
    (hs : ∀ i, listGroup (s i) = ⊤) (hd : ∀ i, listGroup (d i) = ((a i).projection (J i)).ker)
    (hw : ∀ i, (a i).nucleus (J i) ≤ listGroup (w i))
    (nw : ∀ i, (listGroup (w i)).Normal)
    (xs : PermList Γ (fun i => (s i).map ((a i).repr (J i))))
    (xd : PermList Γ (fun i => (d i).map ((a i).repr (J i))))
    (xw : PermList Γ (fun i => (w i).map ((a i).repr (J i))))

include span hk hs hd hw nw xs xd xw

theorem Entry.gap (h : Entry Γ a l) :
    ∃ r : ∀ i, List (J i), PermList Γ (fun i => (r i).map ((a i).repr (J i))) ∧
      (∀ i, listGroup (w i) ⊔ listGroup (r i) = ⊤) ∧
      ∀ i, Gap (((a i).names (J i)).onGroup (listGroup (r i)).subtype)
        (((a i).projection (J i)).ker.subgroupOf (listGroup (r i))) (a i).z.t := by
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
  have nr : ∀ i j, (listGroup (w i) ⊓ listGroup (t i j) : Subgroup (J i)).Normal := by
    intro i j
    rw [et]
    infer_instance
  obtain ⟨r,xr,hr,sol⟩ := LocalSylow.parts (fun i => (a i).repr (J i))
    (fun i => (a i).repr_inj (J i)) h.degree s w t span.rows
    scale xs xw hs (by
      intro β Δ e inc j hj
      exact (h.pull inc).blockList (fun i => J (e i)) (fun i => d (e i))
        (fun i => B (e i) (j i)) ((h.pull inc).mask (span.pull inc) j hj) (Word.weaken xd inc)) sm nr
  refine ⟨r,xr,fun i => by rw [sup_comm,hr],?_⟩
  intro i
  apply LocalGap.sufficient _ _ _ _ ((a i).sees (J i))
  intro U hu
  obtain ⟨j,rfl⟩ := Support.complete (l i) (h.full i) U (hu.trans_eq (hk i).symm)
  have g := sol i j
  rw [et] at g
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective
    (inf_le_inf (inf_le_inf (hw i) le_rfl) le_rfl))

end Node

end GI.LogSquared.FrameRAM
end
