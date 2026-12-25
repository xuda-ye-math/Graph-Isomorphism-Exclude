module

public import GITheory.Auxiliary.Radical.Defect

@[expose] public section

/-!
# Transport on the layer after removing translations

The transformed difference is a transported difference plus a
commutator with the defect. For a pair in the thin kernel that
commutator vanishes. This proves stability of the translation space.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

variable (g h : L.motions)

def offset := L.cls (L.defect g)

theorem change (r : L.matched) :
    L.delta (L.conjugate g r) =
      L.cls (L.raw g (L.diff r)) + L.linear (L.offset g) (L.conjugate g r) := by
  let t := L.conjugate g r
  have he : bar F t.val.1 = bar F t.val.2 := L.proj_snd t
  change L.cls (L.diff (L.conjugate g r)) = _ + (L.cls (L.pre t.val.1 (L.defect g)) -
    L.cls (L.post t.val.2 (L.defect g)))
  rw [L.diff_conjugate,map_sub,map_add,← L.pre_eq he,L.post_eq he,add_sub_assoc]

theorem thin_linear {r : L.matched} (hr : r ∈ L.thin) (x : L.V) : L.linear x r = 0 := by
  obtain ⟨v,rfl⟩ := L.repr x
  obtain ⟨ha,hb⟩ := (L.thin_iff r).mp hr
  change L.cls (L.pre r.val.1 v) - L.cls (L.post r.val.2 v) = 0
  rw [(L.zero_iff _).mpr (L.pre_zero _ (bar_zero.mpr ha) _),
    (L.zero_iff _).mpr (L.post_zero _ (bar_zero.mpr hb) _),sub_zero]

theorem raw_stable : L.Z ≤ L.Z.comap (L.raw g) := by
  refine sup_le (fun _ h => L.lower_le (L.raw_lower g h)) ?_
  rintro _ ⟨r,hr,rfl⟩
  rw [Submodule.mem_comap,← L.zero_iff]
  have ht := L.change g r
  have he := L.thin_conjugate g hr
  rw [L.thin_zero _ he,L.thin_linear he,add_zero] at ht
  exact ht.symm

def act := L.Z.mapQ L.Z (L.raw g) (L.raw_stable g)

theorem act_cls (x : L.U) : L.act g (L.cls x) = L.cls (L.raw g x) := rfl

theorem act_one (x : L.V) : L.act 1 x = x := by
  obtain ⟨v,rfl⟩ := L.repr x
  rw [act_cls,raw_one]

theorem act_mul (x : L.V) : L.act (g*h) x = L.act h (L.act g x) := by
  obtain ⟨v,rfl⟩ := L.repr x
  rw [act_cls,act_cls,act_cls,raw_mul]

theorem offset_mul : L.offset (g*h) = L.act h (L.offset g) + L.offset h := by
  simp only [offset,defect_mul,map_add,act_cls]

theorem offset_one : L.offset 1 = 0 := by rw [offset,defect_one,map_zero]

theorem conjugate_delta (r : L.matched) :
    L.delta (L.conjugate g r) =
      L.act g (L.delta r) + L.linear (L.offset g) (L.conjugate g r) := L.change g r

end Layer

end GI.Auxiliary.Radical
