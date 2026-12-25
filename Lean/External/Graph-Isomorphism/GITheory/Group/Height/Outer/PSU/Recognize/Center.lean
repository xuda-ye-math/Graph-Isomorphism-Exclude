module

public import GITheory.Group.Height.Outer.PSU.Recognize.Axis

@[expose] public section

/-!
# The center in hyperbolic coordinates

A central element is scalar on both hyperbolic directions. Commuting
with the translation orbit of the first vector then determines its
action on each middle coordinate.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

open Recognize

theorem central_scalar {z : F} (hz : star z ≠ z) (g : SU ι F)
    (hg : g ∈ Subgroup.center (SU ι F)) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, g.val v = c • v := by
  obtain ⟨t,ht,hs⟩ := Hermitian.skew hz
  let c := (g.val (1,0,0)).1
  have comm := Subgroup.mem_center_iff.mp hg
  have hf : g.val (0,0,1) = c • (0,0,1) :=
    final_axis ht (skew_admissible hs) (comm _)
  have he := first_axis ht hs (comm _) hf
  have hc : c ≠ 0 := by
    intro h
    have h0 := g.val.injective (he.trans (by rw [h,zero_smul,map_zero]))
    simpa using congrArg Prod.fst h0
  have hm (x : ι → F) : g.val (0,x,0) = c • (0,x,0) := by
    obtain ⟨s,hs'⟩ := exists_admissible hz x
    have hu := commutes_at (comm (shift x s hs')) (1,0,0)
    rw [he,map_smul,shift_at_one,decompose,map_add,map_add,map_smul,map_smul,
      hf,he,smul_add,smul_add,smul_comm c s,smul_comm c (1:F)] at hu
    exact add_left_cancel (add_right_cancel hu.symm)
  refine ⟨c,hc,?_⟩
  rintro ⟨a,x,b⟩
  rw [decompose,map_add,map_add,map_smul,map_smul,he,hf,hm,smul_add,smul_add,
    smul_comm c a,smul_comm c b]

theorem central_fix {z : F} (hz : star z ≠ z) (g : SU ι F)
    (hg : g ∈ Subgroup.center (SU ι F)) (he : g.val (0,0,1) = (0,0,1)) : g = 1 := by
  obtain ⟨c,_,hc⟩ := central_scalar hz g hg
  rw [hc] at he
  have he' : c = 1 := by simpa using congrArg (fun x : V ι F => x.2.2) he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [hc,he',one_smul]
  rfl

end GI.Height.OuterBudget.Unitary
