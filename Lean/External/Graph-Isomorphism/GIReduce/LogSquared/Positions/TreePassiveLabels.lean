module

public import GIReduce.LogSquared.Positions.TreePassiveChain

@[expose] public section

/-!
# Separate labels from matrix images when each local matrix kernel is central
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

/-- The passive projection and the actual active labels together determine the element.
For separation only the implication from matrix invisibility to centrality is needed. -/
structure Labels : Prop where
  detect : ∀ g, π g = 1 → (∀ i, f i g = 1) → g = 1
  central : ∀ i g, (∀ v, (A.action i).act g v = v) → f i g ∈ center (T i)

def supported (B : Finset I) := π.ker ⊓ ⨅ i, ⨅ (_ : i ∉ B), (f i).ker

instance supported_normal (B : Finset I) : (supported π f B).Normal := by
  unfold supported
  have _ : (⨅ i, ⨅ (_ : i ∉ B), (f i).ker).Normal :=
    normal_iInf_normal fun _ => normal_iInf_normal fun _ => inferInstance
  infer_instance

theorem supported_iff (B : Finset I) (g : S) :
    g ∈ supported π f B ↔ π g = 1 ∧ ∀ i ∉ B, f i g = 1 := by
  simp only [supported,mem_inf,mem_iInf,MonoidHom.mem_ker]

variable (h : Labels A π f) {P : Subgroup S} [Group.IsPerfect P]
include h

theorem inactive (i : I) (hz : ¬ A.active P i) : P ≤ (f i).ker := by
  have hl : P.map (f i) ≤ center (T i) := by
    rintro _ ⟨g,hg,rfl⟩
    exact h.central i g fun v => Classical.byContradiction fun hn => hz ⟨g,hg,v,hn⟩
  rw [← Subgroup.map_eq_bot_iff]
  by_contra hn
  have _ : Group.IsPerfect (P.map (f i)) := Group.IsPerfect.map (f i)
  have _ := (P.map (f i)).nontrivial_iff_ne_bot.mpr hn
  exact Group.IsPerfect.not_isSolvable (P.map (f i))
    (Group.isSolvable_of_isSolvable_injective (inclusion_injective hl))

theorem cover [Fintype I] [DecidableEq I] (a : I → ℕ) (M t : ℕ)
    (hp : P ≤ π.ker) (hm : A.movement P ≤ 4*t) :
    ∃ B ∈ FrameTree.batches a Finset.univ M t, P ≤ supported π f B := by
  classical
  obtain ⟨B,hb,hi⟩ := FrameTree.covers a Finset.univ M t (Finset.subset_univ (A.support P))
    ((A.support_le P).trans hm)
  refine ⟨B,hb,fun g hg => (supported_iff π f B g).mpr ⟨hp hg,fun i hn => ?_⟩⟩
  exact inactive A π f h i (fun ha => hn (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))) hg

end Passive

end Mixed
end GI.LogSquared.Positions
end

