module

public import GIE.Columns.Roster
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-! # Two disjoint blocks of coordinates -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

variable {m n : ℕ}

def blocks (a : Name m) (b : Name n) : Name (m+n) :=
  (a.disjSum b).map finSumFinEquiv.toEmbedding

theorem left_mem {a : Name m} {b : Name n} (x : Fin m) :
    x.castAdd n ∈ blocks a b ↔ x ∈ a := by
  rw [blocks,← finSumFinEquiv_apply_left]
  exact (Finset.mem_map' (f := finSumFinEquiv.toEmbedding)).trans Finset.inl_mem_disjSum

theorem right_mem {a : Name m} {b : Name n} (x : Fin n) :
    Fin.natAdd m x ∈ blocks a b ↔ x ∈ b := by
  rw [blocks,← finSumFinEquiv_apply_right]
  exact (Finset.mem_map' (f := finSumFinEquiv.toEmbedding)).trans Finset.inr_mem_disjSum

theorem blocks_eq {a c : Name m} {b d : Name n} :
    blocks a b = blocks c d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    exact ⟨Finset.ext fun i => by rw [← left_mem (b := b),e,left_mem],
      Finset.ext fun i => by rw [← right_mem (a := a),e,right_mem]⟩
  · rintro ⟨rfl,rfl⟩; rfl

def combine (a : Perm (Fin m)) (b : Perm (Fin n)) : Perm (Fin (m+n)) :=
  finSumFinEquiv.permCongr (a.sumCongr b)

def parallel {G : Type} [Group G] (a : G →* Perm (Fin m)) (b : G →* Perm (Fin n)) :
    G →* Perm (Fin (m+n)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (a.prod b))

variable (a : Perm (Fin m)) (b : Perm (Fin n))

theorem left_apply (x : Fin m) : combine a b (x.castAdd n) = (a x).castAdd n := by
  rw [combine,← finSumFinEquiv_apply_left]
  simp [Equiv.permCongr_apply]

theorem right_apply (x : Fin n) : combine a b (Fin.natAdd m x) = Fin.natAdd m (b x) := by
  rw [combine,← finSumFinEquiv_apply_right]
  simp [Equiv.permCongr_apply]

theorem pushed {I : Type} (g : Perm I) (s : Finset I) (i : I) :
    i ∈ push g s ↔ g⁻¹ i ∈ s := by
  rw [push,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,e⟩
    rw [← e]; simpa using hx
  · exact fun h => ⟨_,h,Equiv.apply_symm_apply _ _⟩

theorem combine_inv : (combine a b)⁻¹ = combine a⁻¹ b⁻¹ := by
  apply Equiv.ext
  intro i
  apply (combine a b).injective
  simp only [Equiv.Perm.inv_def,Equiv.apply_symm_apply]
  induction i using Fin.addCases with
  | left i => simp [left_apply]
  | right i => simp [right_apply]

theorem blocks_push (s : Name m) (t : Name n) :
    push (combine a b) (blocks s t) = blocks (push a s) (push b t) := by
  ext i
  induction i using Fin.addCases with
  | left i => rw [pushed,combine_inv,left_apply,left_mem,left_mem,pushed]
  | right i => rw [pushed,combine_inv,right_apply,right_mem,right_mem,pushed]

end GIE.Records
