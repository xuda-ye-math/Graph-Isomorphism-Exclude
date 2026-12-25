module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Cuts
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Root

@[expose] public section

/-!
# Pointwise action on the base row

In the first test the active subgroup is transitive in the row,
so a commuting element fixing one child fixes them all. In the
second test the passive subgroup is normal in the center stabilizer
and fixes the first block, so it fixes every block over that center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open Recursion

namespace Cuts

variable {G I Z : Type} [Group G] [Fintype I] [DecidableEq I] {s : ℕ}
    (p : Parts G s I) (H : Subgroup G) (d : Finset I) (σ : RightAction G Z)
    (z : Z) (D : Deck G)

omit [DecidableEq I] in
theorem normal : H ≤ Subgroup.normalizer (active p H d : Set G) := by
  have e := Subgroup.le_normalizer_map (H := Centers.side p H d) H.subtype
  rw [Subgroup.normalizer_eq_top,Subgroup.map_top,H.range_subtype] at e
  exact e

private theorem base_mem (h : UnitBase D) {w : Z} (hw : w ∈ D.subset σ z (deckBase D)) :
    ∃ g ∈ D.J, σ.act z g = w := by
  obtain ⟨g,hg,e⟩ := hw
  rw [← D.rep_eq,h] at hg
  exact ⟨g,by simpa only [inv_one,mul_one] using (cosets_iff D.J g 1).mp hg,e⟩

structure Pinned : Prop where
  unit : UnitBase D
  active_le : active p H d ≤ D.J
  leaf_le : σ.stabilizer z ≤ D.J
  fixed : ∀ b ∈ passive p H (σ.stabilizer z) d,
    ∀ w ∈ D.subset σ z (deckBase D), σ.act w b = w

theorem blocks (h : UnitBase D) (a : σ.stabilizer z ≤ H)
    (e : D.J = σ.stabilizer z ⊔ active p H d) : Pinned p H d σ z D := by
  refine ⟨h,e ▸ le_sup_right,e ▸ le_sup_left,?_⟩
  intro b hb w hw
  obtain ⟨g,hg,rfl⟩ := base_mem σ z D h hw
  have c : g ∈ (↑D.J : Set G) := hg
  rw [e,Subgroup.coe_mul_of_left_le_normalizer_right _ _ (a.trans (normal p H d))] at c
  obtain ⟨k,hk,x,hx,rfl⟩ := Set.mem_mul.mp c
  have u : x ∈ (embed p H d).range := (range p H d).symm ▸ hx
  obtain ⟨v,rfl⟩ := u
  rw [σ.act_mul,(σ.mem_stabilizer _ _).mp hk,← σ.act_mul,← commute p H _ d _ hb,
    σ.act_mul,(σ.mem_stabilizer _ _).mp hb.2]

theorem centers (h : UnitBase D) (e : D.J = H) (a : σ.stabilizer z ≤ H)
    (f : active p H dᶜ ≤ σ.stabilizer z) : Pinned p H d σ z D := by
  refine ⟨h,e ▸ Subgroup.map_subtype_le _,e ▸ a,?_⟩
  intro b hb w hw
  obtain ⟨g,hg,rfl⟩ := base_mem σ z D h hw
  have hi := normal p H dᶜ (show g ∈ H from e ▸ hg)
  have hu : g * b * g⁻¹ ∈ σ.stabilizer z :=
    f ((Subgroup.mem_normalizer_iff.mp hi b).mp hb.1)
  have he := congrArg (fun t => σ.act t g) ((σ.mem_stabilizer _ _).mp hu)
  change σ.act (σ.act z (g * b * g⁻¹)) g = σ.act z g at he
  rwa [← σ.act_mul,inv_mul_cancel_right,σ.act_mul] at he

end Cuts

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
