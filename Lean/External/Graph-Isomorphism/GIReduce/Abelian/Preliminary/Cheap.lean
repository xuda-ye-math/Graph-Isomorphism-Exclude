module

public import GIReduce.Abelian.Preliminary.Stage

@[expose] public section

/-!
# Single ordinary conversion in the small branch

When the right side is already a full preimage, the original left
side need not be saturated. This is the form supplied by the two
direct entry points. The emitted test uses their original lists.
-/

namespace GI.Abelian.Preliminary.Request

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H P : Type} [Group H] {G : Type*} [Group G] (r : Request H)

def conversion : Query (@Stage.Reply H P H) r.Reply :=
  .ask (.ordinary ⟨firstCopy r,r.second⟩) .done

theorem conversion_schedule (service : ∀ x : Stage H P H, x.Reply) :
    Stage.Schedule (r.conversion.requests service) :=
  .single _

variable (q : H →* G)

def Full := q ⁻¹' (q '' r.second.solutions) = r.second.solutions

theorem full_iff : r.Full q ↔ q.ker ≤ r.right := by
  constructor
  · intro h x hx
    have ht : x*r.second.rep ∈ q ⁻¹' (q '' r.second.solutions) :=
      ⟨r.second.rep,mem_rightSet_self _ _,
        by rw [map_mul,MonoidHom.mem_ker.mp hx,one_mul]⟩
    exact (mul_mem_rightSet x _ _).mp (h.le ht)
  intro h
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro y ⟨x,hx,he⟩
  have hk : y*x⁻¹ ∈ r.right := h (by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel])
  change y*r.second.rep⁻¹ ∈ r.right
  simpa only [mul_assoc,inv_mul_cancel_left] using
    r.right.mul_mem hk (show x*r.second.rep⁻¹ ∈ r.right from hx)

theorem rebase_full {Q : Type*} [Group Q] (θ : H →* Q) (L : Lifts θ r.left)
    (h : r.Full q) : (r.rebase θ L).Full q := by
  rw [full_iff]
  exact (r.full_iff q).mp h

theorem conversion_correct [Group P] (service : ∀ x : Stage H P H, x.Reply)
    (Z : Subgroup G) (h : r.Full q)
    (hr : ∀ x ∈ r.conversion.requests service, Stage.Good q Z x (service x)) :
    r.Good q (r.conversion.run service) := by
  have hh : answers (r.conversion.run service) =
      (firstCopy r).solutions ∩ r.second.solutions := hr _ List.mem_cons_self
  rw [Good,hh,← show q ⁻¹' (q '' r.second.solutions) = r.second.solutions from h,
    Set.image_inter_preimage,firstCopy_image]
  rfl

end GI.Abelian.Preliminary.Request
