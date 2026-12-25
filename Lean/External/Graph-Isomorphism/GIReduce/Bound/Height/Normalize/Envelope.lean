module

public import GIReduce.Bound.Height.Normalize.Extend

@[expose] public section

/-!
# A computed envelope and a coordinate independence certificate

The generators of the new common hull are formed by restricting
kernel generators to single rows and adding the old lifts. The
original paired representative is retained. If the old coset is
already full, every homogeneous common patch belongs to the old
common group.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (z : GeneratorCoset (A.Product B))
    (u : Perm n) (hz : z.solutions ⊆ A.equality B u)

def enlarged : GeneratorCoset (A.Product B) :=
  let C := A.normalized B z
  ⟨C.presented.complete.map (C.joined (A.common_left B z u hz) (A.common_right B z)),z.rep⟩

theorem enlarged_range :
    (A.enlarged B z u hz).solutions =
      Set.range (A.extended B (A.normalized B z) (A.common_left B z u hz)
        (A.common_right B z) z) := by
  erw [GeneratorCoset.solutions,enlarged,listGroup_map,
    (A.normalized B z).presented.complete_eq,Subgroup.map_top]
  ext p
  rw [mem_rightSet]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(congrArg (fun b => b*z.rep) hv).trans (inv_mul_cancel_right _ _)⟩
  rintro ⟨v,rfl⟩
  exact ⟨v,(mul_inv_cancel_right _ _).symm⟩

theorem enlarged_eq :
    (A.enlarged B z u hz).solutions = A.envelope B u z.solutions := by
  rw [A.enlarged_range,A.extended_eq B _ _ _ z u (A.representative B z u hz),← A.put_range B z u hz]
  rfl

theorem enlarged_full : A.FullRows B u (A.enlarged B z u hz).solutions := by
  rw [A.enlarged_eq]
  exact A.envelope_full _ _ _

include hz in
theorem common_independent (hr : A.FullRows B u z.solutions) :
    (A.normalized B z).Independent := by
  let C := A.normalized B z
  let ha := A.common_left B z u hz
  let hb := A.common_right B z
  intro g i
  let p := C.projection.patch i (C.projection.prior g)
  have hm : C.joined ha hb p.val * z.rep ∈ z.solutions := by
    apply hr
    rw [← A.enlarged_eq B z u hz,A.enlarged_range]
    exact ⟨p.val,rfl⟩
  exact ⟨C.joined ha hb p.val,(mul_mem_rightSet _ _ _).mp hm,rfl⟩

end GI.Faithful.Linked.Presented.Side
