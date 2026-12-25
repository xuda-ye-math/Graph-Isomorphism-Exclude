module

public import GITheory.Group.Height.Outer.PSU.Base.Conjugation
public import GITheory.Group.Unitary.RankOne

@[expose] public section

/-!
# Identification of the unitary plane and its central quotient

Extension of scalars followed by conjugation in the skew basis identifies
the full special unitary plane with SL₂ of the fixed field. Descending the
entries gives surjectivity for every finite field with a nonidentity
involution, including the two smallest fixed fields.
-/

namespace GI.Height.OuterBudget.Unitary

open Matrix Projective GI.Hermitian
open scoped MatrixGroups

variable {F : Type*} [Field F] [StarRing F] {z a : F}

namespace RankOne

theorem descends (g : SL(2,F)) (hg : ∀ i j, star (g.val i j) = g.val i j) :
    ∃ h : SL(2,fixed F), extend F h = g := by
  let M : Matrix (Fin 2) (Fin 2) (fixed F) := fun i j => ⟨g.val i j,hg i j⟩
  have hd : M.det = 1 := by
    apply Subtype.ext
    rw [Matrix.det_fin_two]
    exact (Matrix.det_fin_two g.val).symm.trans g.property
  exact ⟨⟨M,hd⟩,SpecialLinearGroup.ext _ _ (fun _ _ => rfl)⟩

variable (hz : star z ≠ z) (ha : star a * a = -1)

def embedded : SL(2,fixed F) →* SL(2,F) :=
  (glSpecial (basis hz ha)).toMonoidHom.comp (extend F)

theorem embedded_unitary (g : SL(2,fixed F)) :
    (embedded hz ha g).val ∈ specialUnitaryGroup (Fin 2) F :=
  mem_specialUnitaryGroup_iff.mpr ⟨(fixed_iff hz ha (extend F g)).mpr
    (fun i j => fixed_star (g.val i j)),(embedded hz ha g).property⟩

def hom : SL(2,fixed F) →* specialUnitaryGroup (Fin 2) F where
  toFun g := ⟨(embedded hz ha g).val,embedded_unitary hz ha g⟩
  map_one' := Subtype.ext (congrArg (fun M : SL(2,F) => M.val) (map_one (embedded hz ha)))
  map_mul' g h := Subtype.ext
    (congrArg (fun M : SL(2,F) => M.val) (map_mul (embedded hz ha) g h))

theorem injective : Function.Injective (hom hz ha) := by
  intro g h he
  apply extend_injective
  apply (glSpecial (basis hz ha)).injective
  exact Subtype.ext (congrArg (fun M : specialUnitaryGroup (Fin 2) F => M.val) he)

theorem surjective : Function.Surjective (hom hz ha) := by
  intro M
  have hm := mem_specialUnitaryGroup_iff.mp M.property
  let N : SL(2,F) := ⟨M.val,hm.2⟩
  obtain ⟨g,hg⟩ := (glSpecial (basis hz ha)).surjective N
  have hf : ∀ i j, star (g.val i j) = g.val i j := by
    apply (fixed_iff hz ha g).mp
    rw [hg]
    exact hm.1
  obtain ⟨h,rfl⟩ := descends g hf
  exact ⟨h,Subtype.ext (congrArg (fun M : SL(2,F) => M.val) hg)⟩

noncomputable def equiv : SL(2,fixed F) ≃* specialUnitaryGroup (Fin 2) F :=
  MulEquiv.ofBijective (hom hz ha) ⟨injective hz ha,surjective hz ha⟩

theorem equiv_intertwine (g : SL(2,fixed F)) :
    (equiv hz ha g).val * plane a z = plane a z * (extend F g).val :=
  intertwine (basis hz ha) (extend F g)

end RankOne

variable [Finite F] (hz : star z ≠ z)

noncomputable def rankOneEquiv : SL(2,fixed F) ≃* specialUnitaryGroup (Fin 2) F :=
  RankOne.equiv hz (Classical.choose_spec (norm_neg_one hz))

noncomputable def rankOneProjective :
    PSL(2,fixed F) ≃* (specialUnitaryGroup (Fin 2) F ⧸
      Subgroup.center (specialUnitaryGroup (Fin 2) F)) :=
  QuotientGroup.congr _ _ (rankOneEquiv hz) (Subgroup.map_center_eq (rankOneEquiv hz))

end GI.Height.OuterBudget.Unitary
