module

public import GIReduce.Table.Fixed.Joint.Columns
public import GITheory.Table.Label.Coordinates

@[expose] public section

/-!
# Acting by conjugation on the simple coordinates

An element of D acting trivially by conjugation belongs to the
denominator, because the direct product of nonabelian simple groups
has trivial center. The denominator already fixes the row set.
-/

namespace GI.Tables.Fixed.Joint.Section

open GI.ChiefStep GI.Simple

variable {H T : Type} [Group H] [Group T] {s d a : ℕ}
    (x : Section d s H) (e : sectionGroup x.B x.U ≃* (Fin a → T))

def conjugation : x.acting →* MulAut (Fin a → T) :=
  (Simple.conjugation e).comp ((QuotientGroup.mk' x.B).comp x.acting.subtype)

def code (g : x.acting) (hg : g ∈ x.D) : sectionGroup x.B x.U :=
  ⟨QuotientGroup.mk' x.B g.val,g.val,hg,rfl⟩

theorem conjugate_inner (g : x.acting) (hg : g ∈ x.D) :
    x.conjugation e g = MulAut.conj (e (x.code g hg)) :=
  Simple.conjugation_inner e (x.code g hg)

theorem fixes_of_lower (g : x.acting) (hg : g.val ∈ x.B) : g ∈ x.L := by
  apply x.children.injective
  change x.children.atRow (x.children.action.act x.origin g) = _
  rw [x.children.equivariant]
  exact (x.source.ker_iff_fixed g.val).mp (x.kernel hg) _

theorem fixes_same_code (g h : x.acting) (hg : g ∈ x.D) (hh : h ∈ x.D)
    (he : x.code g hg = x.code h hh) : g ∈ x.L ↔ h ∈ x.L := by
  have hx : x.action.act x.origin g = x.action.act x.origin h := by
    apply x.children.injective
    change x.children.atRow (x.children.action.act x.origin g) =
      x.children.atRow (x.children.action.act x.origin h)
    rw [x.children.equivariant,x.children.equivariant]
    exact Transversal.act_eq_of_code x.source x.kernel _ (congrArg Subtype.val he)
  exact hx.congr_left

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem inner_trivial (y : Fin a → T) (hy : MulAut.conj y = 1) : y = 1 := by
  have hc : y ∈ Subgroup.center (Fin a → T) := by
    rw [Subgroup.mem_center_iff]
    intro z
    have hz := DFunLike.congr_fun hy z
    rw [MulAut.conj_apply] at hz
    exact (mul_inv_eq_iff_eq_mul.mp hz).symm
  rw [Subgroup.center_pi,Subgroup.mem_pi] at hc
  funext i
  have he := hc i (Set.mem_univ i)
  rw [Simple.center_bot,Subgroup.mem_bot] at he
  exact he

theorem kernel_le : x.D ⊓ (x.conjugation e).ker ≤ x.L := by
  intro g hg
  have he := MonoidHom.mem_ker.mp hg.2
  rw [x.conjugate_inner e g hg.1] at he
  have hz := inner_trivial _ he
  have hc : x.code g hg.1 = 1 := e.injective (hz.trans (map_one e).symm)
  exact x.fixes_of_lower g ((QuotientGroup.eq_one_iff g.val).mp (congrArg Subtype.val hc))

end GI.Tables.Fixed.Joint.Section
