module

public import GIReduce.Abelian.Preliminary.Cheap

@[expose] public section

/-!
# Reusing the top sifter after normalization

The lifted first subgroup is restricted only on its top image. Its
kernel list stays unchanged, and the previous choice of lifts is valid
on the smaller image. Normalization therefore requires no second sifter.
-/

namespace GI.Abelian.Preliminary.Request

open GI.Faithful

variable {H Q : Type*} [Group H] [Group Q] (r : Request H)
    (θ : H →* Q) (L : Lifts θ r.left) (h : r.left.map θ = ⊤)

def rebaseLifts : Lifts θ (r.rebase θ L).left where
  pick := L.pick
  inside y hy := by
    rw [r.rebase_left θ L h] at hy ⊢
    obtain ⟨x,hx,rfl⟩ := hy
    have e : θ x ∈ r.left.map θ := ⟨x,hx.1,rfl⟩
    have hk : θ (L.pick (θ x)) ∈ r.right.map θ := by
      rw [L.maps _ e]
      exact hx.2
    exact ⟨L.inside _ e,hk⟩
  maps y _ := L.maps _ (h.symm ▸ Subgroup.mem_top _)
  kernel := L.kernel
  kernel_eq := by
    rw [L.kernel_eq,r.rebase_left θ L h]
    ext x
    exact ⟨fun h => ⟨⟨h.1,θ.ker_le_comap _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem rebase_kernel :
    (r.rebaseLifts θ L h).kernel = L.kernel := rfl

end GI.Abelian.Preliminary.Request
