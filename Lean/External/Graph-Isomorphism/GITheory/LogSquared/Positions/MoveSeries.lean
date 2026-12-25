module

public import GITheory.LogSquared.Positions.MoveFlag
public import GITheory.Abelian.Types.Factors

@[expose] public section

/-!
# A common series for all the subgroups tested on a module
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

def SimpleFlag {n : ℕ} (A : Flag ρ Y n) : Prop :=
  ∀ i : Fin n, Step ρ Y (A.term i.castSucc) (A.term i.succ)

theorem chain [Finite V] {W : Submodule E V} (hw : Preserves ρ Y W) :
    ∃ (n : ℕ) (f : Fin (n+1) → Submodule E V), f 0 = ⊥ ∧ f (Fin.last n) = W ∧
      ∀ i : Fin n, Step ρ Y (f i.castSucc) (f i.succ) := by
  by_cases h : W = ⊥
  · exact ⟨0,fun _ => ⊥,rfl,h.symm,fun i => Fin.elim0 i⟩
  obtain ⟨B,hB⟩ := predecessor (show StableOn ρ Y W from hw) h
  obtain ⟨n,f,hf,hl,ha⟩ := chain (W := B) hB.small
  let g : Fin (n+2) → Submodule E V := Fin.snoc f W
  refine ⟨n+1,g,?_,?_,?_⟩
  · simp only [g,Fin.snoc_apply_zero,hf]
  · simp only [g,Fin.snoc_last]
  intro i
  induction i using Fin.lastCases with
  | last =>
    change Step ρ Y (g (Fin.last n).castSucc) (g (Fin.last (n+1)))
    unfold g
    rw [Fin.snoc_castSucc,Fin.snoc_last,hl]
    exact hB
  | cast i =>
    change Step ρ Y (g i.castSucc.castSucc) (g i.succ.castSucc)
    simpa only [g,Fin.snoc_castSucc] using ha i
termination_by finrank E W
decreasing_by
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  exact Submodule.finrank_lt_finrank_of_lt hB.strict

theorem exists_flag [Finite V] : ∃ n, ∃ A : Flag ρ Y n, SimpleFlag ρ Y A := by
  obtain ⟨n,f,hf,hl,h⟩ := chain ρ Y (W := ⊤) (fun _ _ _ _ => Submodule.mem_top)
  have hst (i : Fin (n+1)) : Preserves ρ Y (f i) := by
    induction i using Fin.cases with
    | zero =>
      rw [hf]
      intro g _ v hv
      rw [show v = 0 from hv,map_zero]
      exact Submodule.zero_mem _
    | succ i => exact (h i).large
  exact ⟨n,⟨f,hf,hl,hst,fun i => (h i).strict.le⟩,h⟩

variable {n : ℕ} (A : Flag ρ Y n)

def Flag.restrict {H : Subgroup G} (h : H ≤ Y) : Flag ρ H n :=
  ⟨A.term,A.first,A.last,fun i g hg => A.stable i g (h hg),A.next⟩

def Flag.size (i : Fin n) := finrank E (A.term i.succ) - finrank E (A.term i.castSucc)

theorem Flag.total [FiniteDimensional E V] :
    ∑ i, A.size ρ Y i = finrank E V := by
  have h := telescope (n := n) (fun i => finrank E (A.term i))
  have he (i : Fin n) : finrank E (A.term i.succ) =
      A.size ρ Y i + finrank E (A.term i.castSucc) :=
    (Nat.sub_add_cancel (Submodule.finrank_mono (A.next i))).symm
  simp only [he,Finset.sum_add_distrib] at h
  rw [A.first,A.last,finrank_bot,finrank_top] at h
  omega

end Movement

end GI.LogSquared.Positions
end

