module

public import GITheory.Bound.Linked.Support

@[expose] public section

/-!
# Grouping actions by equality of kernels

For each row use the kernel of its point action inside the top
kernel. The conjugation law shows that equality of these kernels
is an invariant equivalence relation on the row set.
-/

namespace GI.Faithful.Linked

variable {G Q I J X : Type*} [Group G] [Group Q] (S : System G Q I X)

abbrev System.rowKernel (i : I) := S.fixing (S.fiber i)

theorem System.conjugate_row {g h : G} {i : I} (hh : h ∈ S.rowKernel i) :
    g⁻¹*h*g ∈ S.rowKernel (S.rows.act i (S.top g)) := by
  refine ⟨by rw [map_mul,map_mul,map_inv,hh.1,mul_one,inv_mul_cancel],?_⟩
  intro x hx
  rw [S.points.act_mul,S.points.act_mul,hh.2 _ (S.back rfl hx),S.points.inv_act]

theorem System.rowKernel_mono {i j : I} (h : S.rowKernel i ≤ S.rowKernel j) (g : G) :
    S.rowKernel (S.rows.act i (S.top g)) ≤ S.rowKernel (S.rows.act j (S.top g)) := by
  intro x hx
  have hi := S.conjugate_row (g := g⁻¹) hx
  rw [map_inv,S.rows.act_inv,inv_inv] at hi
  have hj := S.conjugate_row (g := g) (h hi)
  rwa [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at hj

theorem System.rowKernel_move (h : Function.Surjective S.top) {i j : I}
    (he : S.rowKernel i = S.rowKernel j) (q : Q) :
    S.rowKernel (S.rows.act i q) = S.rowKernel (S.rows.act j q) := by
  obtain ⟨g,rfl⟩ := h q
  exact le_antisymm (S.rowKernel_mono he.le g) (S.rowKernel_mono he.ge g)

structure Grouping (S : System G Q I X) (J : Type*) where
  label : I → J
  action : RightAction Q J
  coherent : ∀ i q, label (S.rows.act i q) = action.act (label i) q
  uniform : ∀ i j, label i = label j → S.rowKernel i = S.rowKernel j

namespace Grouping

variable {S : System G Q I X} (A : Grouping S J)

def grouped : System G Q J X where
  top := S.top
  rows := A.action
  points := S.points
  fiber p := {x | ∃ i, A.label i = p ∧ x ∈ S.fiber i}
  moves := by
    rintro g _ x ⟨i,rfl,hx⟩
    exact ⟨_,A.coherent i _,S.moves g i x hx⟩

theorem same_kernel (i : I) : A.grouped.rowKernel (A.label i) = S.rowKernel i := by
  ext g
  constructor
  · exact fun h => ⟨h.1,fun x hx => h.2 x ⟨i,rfl,hx⟩⟩
  intro h
  refine ⟨h.1,?_⟩
  rintro x ⟨j,hj,hx⟩
  exact (show g ∈ S.rowKernel j from (A.uniform j i hj).ge h).2 x hx

theorem split (h : A.grouped.Independent) (p : J) (g : G) (hg : S.top g = 1) :
    ∃ k, S.top k = 1 ∧ g*k⁻¹ ∈ A.grouped.rowKernel p ∧
      ∀ q, q ≠ p → k ∈ A.grouped.rowKernel q := by
  obtain ⟨k,hk,he⟩ := h p g hg
  refine ⟨k,hk.1,⟨by rw [map_mul,map_inv,show A.grouped.top g = 1 from hg,hk.1,
    inv_one,mul_one],?_⟩,fun q hq => ⟨hk.1,fun _ hx => A.grouped.fixes_others hk hq hx⟩⟩
  intro x hx
  rw [A.grouped.points.act_mul,he x hx,A.grouped.points.act_inv]

end Grouping
end GI.Faithful.Linked
