module

public import GITheory.LogSquared.Positions.MoveTrace
public import GITheory.LogSquared.Positions.MoveIncidence

@[expose] public section

/-!
# Transport of whole active sets without matching composition series
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n) {I : Type} [Fintype I] (B : I → Subgroup G)

def Flag.active (j : Fin n) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ¬ Silent ρ (B i) (A.term j.castSucc) (A.term j.succ)

theorem Flag.mem_active (j : Fin n) (i : I) :
    i ∈ A.active ρ Y B j ↔ ¬ Silent ρ (B i) (A.term j.castSucc) (A.term j.succ) := by
  classical
  simp [active]

/-- It suffices that activity is transported. The conjugate of a lift
need not be the chosen lift of its image. -/
def Symmetric (F : I → Finset I) : Prop :=
  ∀ i, ∀ x ∈ F i, ∃ (g : G) (σ : Equiv.Perm I),
    g ∈ Subgroup.normalizer (Y : Set G) ∧ σ i = x ∧
    ∀ j : Fin n, ∀ l, Silent ρ (B (σ l)) (A.term j.castSucc) (A.term j.succ) →
      Silent ρ ((B l).map (MulAut.conj g).toMonoidHom) (A.term j.castSucc) (A.term j.succ)

theorem Flag.coverage (ha : SimpleFlag ρ Y A) (hb : ∀ i, B i ≤ Y) (F : I → Finset I)
    (ht : Symmetric ρ Y A B F) : Incidence.Covers (A.active ρ Y B) F := by
  classical
  intro j i hi x hx
  obtain ⟨g,σ,hg,rfl,hs⟩ := ht i x hx
  obtain ⟨k,hk⟩ := trace_conjugate ρ Y A (ha j) g hg
  have h (l : I) (hl : l ∈ A.active ρ Y B j) : σ l ∈ A.active ρ Y B k :=
    (A.mem_active ρ Y B k _).mpr fun hn =>
      hk _ (hb l) ((A.mem_active ρ Y B j l).mp hl) (hs k l hn)
  refine ⟨k,h i hi,?_⟩
  exact Finset.card_le_card_of_injOn σ h σ.injective.injOn

end Movement

end GI.LogSquared.Positions
end

