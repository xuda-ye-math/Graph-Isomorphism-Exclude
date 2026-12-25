module

public import GIReduce.Bound.LogSquared.Factors.Merge
public import GIReduce.Bound.Height.Forward
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Select

@[expose] public section

/-!
# A faithful domain for recognition of the seed

Read the exposed action through paired generators. Extending by
the identity outside the preimage makes the map independent of the
chosen quotient representative.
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

open GI.Service

abbrev projection : z.K →* z.T := x.project.subgroupMap z.K

def exposed : Exposure (projection z) (Fintype.card (Fin s)) :=
  letI := (x.domain.restrict z.K).faithful.decidableEq
  (x.domain.restrict z.K).expose z.groupGens (inside_generates _ _ _)
    (projection z) (x.project.subgroupMap_surjective _) z.groupLow z.groupLow_exact

def forward : z.K →* (exposed z).A :=
  (exposed z).forward z.groupLow (x.domain.restrict z.K) z.groupLow_exact

abbrev preimage := z.K.map x.U.subtype

theorem low : x.B ≤ preimage z := by
  intro b hb
  let g : x.U := ⟨b,x.factor.chief.strict.le hb⟩
  exact ⟨g,z.above (by rw [x.projection_ker]; exact hb),rfl⟩

def unwrap : preimage z →* z.K where
  toFun a := ⟨⟨a.val,by obtain ⟨g,_,hg⟩ := a.property; exact hg ▸ g.property⟩,by
    obtain ⟨g,hg,he⟩ := a.property
    exact (show g = (⟨a.val,_⟩ : x.U) from Subtype.ext he) ▸ hg⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def inPreimage (a : H) : Decidable (a ∈ preimage z) :=
  decidable_of_iff (Fibers.member x.base (z.gens.map x.U.subtype) a = true)
    ((Fibers.member_spec _ _ _).trans (by rw [listGroup_map,z.generated]))

def extend (g : H) : (exposed z).A :=
  letI := inPreimage z g
  if h : g ∈ preimage z then forward z (unwrap z ⟨g,h⟩) else 1

theorem constant (g b : H) (he : (QuotientGroup.leftRel x.B) g b) :
    extend z g = extend z b := by
  have h := low z (QuotientGroup.leftRel_apply.mp he)
  have ht : g ∈ preimage z ↔ b ∈ preimage z :=
    ⟨fun hg => by simpa using (preimage z).mul_mem hg h,
      fun hb => by simpa using (preimage z).mul_mem hb ((preimage z).inv_mem h)⟩
  unfold extend
  by_cases hg : g ∈ preimage z
  · rw [dite_eq_left hg,dite_eq_left (ht.mp hg),(forward z).eq_iff]
    have hk : (forward z).ker = (projection z).ker :=
      (exposed z).forward_ker z.groupLow (x.domain.restrict z.K) z.groupLow_exact
    rw [hk,← (projection z).eq_iff]
    exact Subtype.ext (Subtype.ext (Quotient.sound he))
  rw [dite_eq_right hg,dite_eq_right (mt ht.mpr hg)]


end GI.LogSquared.Wide.Factors
end
