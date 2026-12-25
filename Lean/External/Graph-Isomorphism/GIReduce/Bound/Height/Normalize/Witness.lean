module

public import GIReduce.Bound.Height.Normalize.Project

@[expose] public section

/-!
# Extracting homogeneous witnesses at an envelope fixed point

When a restricted side has the same independent envelope, every
kernel value on one row is still realizable on that side. This
holds for each row separately and does not assert simultaneous
realizability of the resulting witnesses.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (z : GeneratorCoset (A.Product B))
    (u : Perm n) (hz : z.solutions ⊆ A.equality B u)

variable (X : Set (A.Product B)) (hx : X ⊆ z.solutions)
    (hr : z.solutions ⊆ A.envelope B u X)

include hx hr in
theorem kernel_witness (i : Fin k) (g : (A.normalized B z).projection.top.ker) :
    ∃ b : (A.normalized B z).projection.top.ker, A.put B z u hz b.val ∈ X ∧
      (A.normalized B z).projection.original.coordinate i b =
        (A.normalized B z).projection.original.coordinate i g := by
  let C := A.normalized B z
  obtain ⟨j,rfl⟩ := (x.P.rows (B.projection.read z.rep.2)).surjective i
  obtain ⟨p,hp,ht,he⟩ := (hr (A.put_mem B z u hz g.val)).2.2 j
  obtain ⟨v,rfl⟩ := A.put_onto B z u hz (hx hp)
  have hv : C.projection.top v = C.projection.top g.val :=
    Subtype.ext ((A.translated_top B z (A.commonMap B z u hz v)
      (A.commonMap B z u hz g.val)).mp ht)
  let b : C.projection.top.ker := ⟨v,hv.trans g.property⟩
  exact ⟨b,hp,(C.projection.coordinates_equal _ b g).mpr
    ((A.translated_row B z (A.commonMap B z u hz v) (A.commonMap B z u hz g.val) j).mp he)⟩

end GI.Faithful.Linked.Presented.Side

namespace GI.Faithful.Linked.Presented.Common.Inside

open GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {C : x.Common} {A : x.Side}
    (h : C.Inside A) {Φ : ℝ} (R : Schedule A.projection Φ)

theorem covers_of_shifted (z : A.projection.hull)
    (he : ∀ i (g : C.projection.top.ker),
      ∃ v : C.projection.top.ker, v.val ∈ h.shifted R z ∧
        C.projection.original.coordinate i v = C.projection.original.coordinate i g) :
    h.Covers R := by
  intro i g
  obtain ⟨a,ha,ha'⟩ := he i g
  obtain ⟨b,hb,hb'⟩ := he i 1
  refine ⟨a*b⁻¹,?_,?_⟩
  · change h.inclusion a.val*z ∈ R.expanded at ha
    change h.inclusion b.val*z ∈ R.expanded at hb
    have hc := R.expanded.mul_mem ha (R.expanded.inv_mem hb)
    rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv]
    rwa [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hc
  erw [map_mul,map_inv,ha',hb',map_one,inv_one,mul_one]

end GI.Faithful.Linked.Presented.Common.Inside
