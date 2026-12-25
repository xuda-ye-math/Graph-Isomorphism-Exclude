module

public import GITheory.Group.Height.Outer.PSU.Recognize.Centralizer
public import GITheory.Group.Height.Outer.PSU.Matrix.Power

@[expose] public section

/-!
# Automorphisms preserve the conjugacy class of the unitary root

Choose a Sylow subgroup containing the translations. Its image has
center precisely the image of the central root. The assertion follows
from conjugacy of Sylow subgroups in the target. This applies to every
central quotient and requires no simplicity assumption.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

variable {T : Type*} [Group T] [Finite F] {z : F}

namespace Recognize

theorem root_middle (hz : star z ≠ z) (q : SU ι F →* T)
    (hk : q.ker ≤ Subgroup.center (SU ι F))
    (S : Subgroup (SU ι F)) (hS : IsPGroup (ringChar F) S) (hh : H ι F ≤ S) :
    root q = middle (S.map q) := by
  have hfix := sylow_axis hz S hS hh
  rw [← map_U]
  apply le_antisymm
  · rintro _ ⟨k,hk',rfl⟩
    refine mem_middle.mpr ⟨⟨_,hh (U_le_H hk'),rfl⟩,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    rw [← map_mul,← map_mul,fixes_root (hfix g hg) k hk']
  intro x hx
  obtain ⟨⟨g,hg,rfl⟩,hc⟩ := mem_middle.mp hx
  refine ⟨g,centralizer hz (hfix g hg) (fun k h => ?_),rfl⟩
  exact quotient_commute q hk hz (hfix g hg) (hfix k (hh h)) (hc _ ⟨k,hh h,rfl⟩)

end Recognize

theorem root_conjugate (q : SU ι F →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (SU ι F)) (hz : star z ≠ z) (a : MulAut T) :
    ∃ g : SU ι F, (root q).map a.toMonoidHom =
      (root q).map (MulAut.conj (q g)).toMonoidHom := by
  let _ : Finite (SU ι F) := Finite.of_injective (fun g : SU ι F => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨S,hh⟩ := (H_isPGroup (p := ringChar F) (ι := ι) (F := F)).exists_le_sylow
  rw [Recognize.root_middle hz q hk S.toSubgroup S.isPGroup hh]
  exact Recognize.conjugate_middle S q hq a

end GI.Height.OuterBudget.Unitary
