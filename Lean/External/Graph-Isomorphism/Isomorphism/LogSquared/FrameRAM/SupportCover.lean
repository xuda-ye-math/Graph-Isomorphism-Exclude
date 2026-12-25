module

public import Isomorphism.LogSquared.FrameRAM.SupportMask

@[expose] public section

/-! # Every support occurs, including the empty support -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Support
open GI.Vector.Coordinates.Decompose.Effective
variable {X : Type} [DecidableEq X] (l : List X) {k : ℕ}

def words (n k : ℕ) := indices (fun _ : Fin k => n+1) (List.finRange k)

theorem count (n k : ℕ) : (words n k).length = (n+1)^k := by
  simp [words,digits_length,List.map_const']

def atRow (k : ℕ) (j : Fin (words l.length k).length) :=
  mask l ((words l.length k).get j)

theorem complete (full : ∀ x, x ∈ l) (B : Finset X) (hb : B.card ≤ k) :
    ∃ j, atRow l k j = B := by
  choose f hf using (fun x => List.mem_iff_get.mp (full x))
  let v : Fin k → Fin (l.length+1) := fun i =>
    if h : i.val < B.toList.length then (f (B.toList.get ⟨i.val,h⟩)).castSucc
    else Fin.last _
  have hv : v ∈ words l.length k := indices_mem _ _ _ (by simp)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
  refine ⟨j,?_⟩
  rw [atRow,hj]
  ext x
  rw [mask,Finset.mem_image]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hr).2
    unfold v at hi
    split at hi
    · rw [← Fin.castSucc_injective _ hi,hf]
      exact Finset.mem_toList.mp (List.get_mem ..)
    exact False.elim ((Fin.castSucc_ne_last r) hi.symm)
  intro hx
  obtain ⟨r,hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hx)
  have hl : B.toList.length ≤ k := by simpa using hb
  refine ⟨f x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r.val,r.isLt.trans_le hl⟩,?_⟩,hf x⟩
  exact (dite_eq_left r.isLt).trans (congrArg (fun z => (f z).castSucc) hr)

end Support

end GI.LogSquared.FrameRAM
end
