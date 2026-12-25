module

public import GITheory.Vector.Affine.System

@[expose] public section

/-!
# Direct component spaces from the complementary fixed spaces

Each component is the joint kernel of all the other factors'
generator differences. The group permutes them transitively.
The sum is direct since each factor fixes the sum of the other
components and the full normal subgroup has no fixed vectors.
-/

namespace GI.Vector.Affine.System

open GI.FiniteAlgebra Subgroup

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {M : Subgroup G} (S : System ρ f M I)

def piece (i : I) : Submodule F V := fixed ρ (rest S.A i)

theorem mem_piece {i : I} {v : V} :
    v ∈ S.piece i ↔ ∀ j, j ≠ i → ∀ a ∈ S.A j, ρ.act a v = v := by
  change rest S.A i ≤ ρ.vectors.stabilizer v ↔ _
  rw [rest,iSup_le_iff]
  simp only [iSup_le_iff]
  rfl

theorem moved (i : I) (g : G) (v : V) (hv : v ∈ S.piece i) :
    ρ.act g v ∈ S.piece (S.labels.act i g) := by
  apply S.mem_piece.mpr
  intro j hj a ha
  have hn : S.labels.act j g⁻¹ ≠ i := by
    intro e
    exact hj ((S.labels.inv_act j g).symm.trans (congrArg (fun z => S.labels.act z g) e))
  have h := (S.moves j g⁻¹ a).mp ha
  rw [inv_inv] at h
  rw [← ρ.act_mul,show g*a = g*a*g⁻¹*g from (inv_mul_cancel_right _ _).symm,
    ρ.act_mul,S.mem_piece.mp hv _ hn _ h]

theorem moves_piece (i : I) (g : G) :
    (S.piece i).map (ρ.act g) = S.piece (S.labels.act i g) := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact S.moved i g v hv
  intro v hv
  have hm := S.moved _ g⁻¹ v hv
  rw [S.labels.act_inv] at hm
  exact ⟨_,hm,ρ.vectors.inv_act v g⟩

theorem joint {i : I} (hn : NoFixed ρ M) {v : V} (hv : v ∈ S.piece i)
    (hf : ∀ a ∈ S.A i, ρ.act a v = v) : v = 0 := by
  have hm : M ≤ ρ.vectors.stabilizer v := (S.full i).ge.trans
    (sup_le (fun g hg => hf g hg) (fun g hg => hv g hg))
  exact hn v (fun _ hg => hm hg)

theorem independent (hn : NoFixed ρ M) : iSupIndep S.piece := by
  intro i
  have he : (⨆ j, ⨆ _ : j ≠ i, S.piece j) ≤ fixed ρ (S.A i) :=
    iSup₂_le fun _ hj _ hv => S.mem_piece.mp hv i (Ne.symm hj)
  exact Submodule.disjoint_def.mpr (fun _ hv hw => S.joint hn hv (he hw))

variable [Finite V] [Finite G] [Finite I] [M.Normal] (hs : ρ.Simple) (hc : ρ.Cocycle f)
    (hm : NoFixed ρ M) (hn : ¬ Principal ρ f)

include hs hc hm hn

theorem nonzero (i : I) : S.piece i ≠ ⊥ := by
  obtain ⟨j,hj⟩ := S.some_fixed hs hc hm hn
  obtain ⟨g,hg⟩ := S.transitive j i
  rw [← hg,← S.moves_piece]
  exact fun e => hj (Submodule.map_injective_of_injective (ρ.bijective g).1
    (e.trans (Submodule.map_bot _).symm))

theorem spans : (⨆ i, S.piece i) = ⊤ := by
  have h (g : G) : (⨆ i, S.piece i).map (ρ.act g) ≤ ⨆ i, S.piece i := by
    rw [Submodule.map_iSup]
    exact iSup_le fun i => (S.moves_piece i g).le.trans (le_iSup _ _)
  obtain ⟨i,hi⟩ := S.some_fixed hs hc hm hn
  exact (hs _ h).resolve_left fun he => hi (bot_unique ((le_iSup S.piece i).trans he.le))

theorem internal [DecidableEq I] : DirectSum.IsInternal S.piece :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨S.independent hm,S.spans hs hc hm hn⟩

end GI.Vector.Affine.System
