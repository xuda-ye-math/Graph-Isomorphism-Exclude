module

public import GITheory.Table.Label.Domain
public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# Transversals from bounded point or subset orbits

The computation takes as many orbit rounds as the supplied cap. If
every reached set stays below that cap, strict growth proves that
all images have been seen. The Schreier representatives are then
exactly a right transversal of the stabilizer inside the named group.
-/

namespace GI.Tables.Label

open GI.Sift

variable {H X : Type} [Group H] {M P : Subgroup H} {l : List H}

theorem Reps.eq_of_one (h : Reps P M l) (hi : ¬ 2 ≤ l.length) : P = M := by
  have hp := h.positive
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  subst l
  obtain ⟨a,ha,he⟩ := h.cover 1 M.one_mem
  rw [List.mem_singleton] at ha
  subst a
  apply le_antisymm h.le
  intro g hg
  obtain ⟨a,ha,hh⟩ := h.cover g hg
  rw [List.mem_singleton] at ha
  subst a
  have ht := he.symm.trans hh
  exact P.inv_mem_iff.mp (by simpa only [Same,one_mul] using ht)

variable [DecidableEq X] (m : Name M) (ρ : RightAction H X) (x : X) (cap : ℕ)

def Capped := ∀ i, (reached ρ x m.gens i).card ≤ cap

theorem Capped.transversal (h : Capped m ρ x cap) :
    Bounded.Transversal ρ x m.gens (stages ρ x m.gens cap) := by
  refine ⟨stages_one _ _ _ _,stages_inside _ _ _ _,?_⟩
  intro g hg
  apply (mem_reached _ _ _).mp
  by_contra hmiss
  exact (h cap).not_gt (strict_growth _ _ _ hg _ hmiss)

theorem Capped.length (h : Capped m ρ x cap) : (stages ρ x m.gens cap).length ≤ cap := by
  rw [← reached_card]
  exact h cap

theorem Capped.reps (h : Capped m ρ x cap) :
    Reps (M ⊓ ρ.stabilizer x) M (stages ρ x m.gens cap) := by
  have ht := h.transversal
  have inside (g : H) (hg : g ∈ stages ρ x m.gens cap) : g ∈ M :=
    m.generated ▸ ht.inside _ hg
  refine ⟨inf_le_left,List.Nodup.of_map _ (stages_nodup _ _ _ _),inside,?_,?_⟩
  · intro g k hg hk he
    apply List.inj_on_of_nodup_map (stages_nodup ρ x m.gens cap) hg hk
    have hs : g * k⁻¹ ∈ ρ.stabilizer x := he.2
    rwa [ρ.mem_stabilizer,ρ.act_mul,ρ.act_eq_iff,inv_inv,eq_comm] at hs
  · intro g hg
    obtain ⟨k,hk,he⟩ := ht.complete g (m.generated.symm ▸ hg)
    refine ⟨k,hk,M.mul_mem (inside _ hk) (M.inv_mem hg),?_⟩
    change k * g⁻¹ ∈ ρ.stabilizer x
    rwa [ρ.mem_stabilizer,ρ.act_mul,ρ.act_eq_iff,inv_inv,eq_comm]

theorem Capped.generated (h : Capped m ρ x cap) :
    listGroup (schreierList ρ x m.gens (stages ρ x m.gens cap)) = M ⊓ ρ.stabilizer x := by
  rw [Bounded.schreier_correct h.transversal,m.generated]

end GI.Tables.Label
