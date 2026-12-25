module

public import GIReduce.Bound.LogSquared.Factors.Expose

@[expose] public section

/-!
# Computing a faithful action of the seed without numbering the quotient
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {x : Joint.Section d s H} (z : x.Seed)

def onSeed (g : z.T) : (exposed z).A :=
  Quotient.lift (extend z) (constant z) g.val.val

theorem onSeed_project (g : z.K) : onSeed z (projection z g) = forward z g := by
  change extend z g.val.val = _
  have h : g.val.val ∈ preimage z := ⟨g.val,g.property,rfl⟩
  unfold extend
  rw [dite_eq_left h]
  rfl

theorem seed_onto : Function.Surjective (projection z) := x.project.subgroupMap_surjective _

def toExposed : z.T →* (exposed z).A where
  toFun := onSeed z
  map_one' := by rw [← map_one (projection z),onSeed_project,map_one]
  map_mul' a b := by
    obtain ⟨g,rfl⟩ := seed_onto z a
    obtain ⟨h,rfl⟩ := seed_onto z b
    rw [← map_mul,onSeed_project,onSeed_project,onSeed_project,map_mul]

theorem faithful : Function.Injective (toExposed z) := by
  intro a b
  obtain ⟨g,rfl⟩ := seed_onto z a
  obtain ⟨h,rfl⟩ := seed_onto z b
  change onSeed z (projection z g) = onSeed z (projection z h) → _
  have hk : (forward z).ker = (projection z).ker :=
    (exposed z).forward_ker z.groupLow (x.domain.restrict z.K) z.groupLow_exact
  rw [onSeed_project,onSeed_project,(forward z).eq_iff,hk,← (projection z).eq_iff]
  exact id

def domain : Service.Domain z.T (exposed z).X where
  ρ := RightAction.ofPerm ((exposed z).A.subtype.comp (toExposed z))
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact (exposed z).A.subtype_injective.comp (faithful z)
  points := (exposed z).points
  covers := (exposed z).covers
  nodup := (exposed z).nodup

theorem domain_size : Fintype.card (exposed z).X ≤ s :=
  (exposed z).degree.trans_eq (Fintype.card_fin _)


end GI.LogSquared.Wide.Factors
end
