module

public import GITheory.Group.Height.Outer.Geck.Bruhat.RankOne

@[expose] public section

/-!
# The Bruhat decomposition

The set U N U is closed under left multiplication by the positive
group, the torus and the simple representatives. Both signs of the
simple root subgroups therefore preserve it.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι) {x g : G}

def Cell (g : G) := ∃ u ∈ D.U, ∃ n ∈ D.N, ∃ v ∈ D.U, g = u*n*v

theorem cell_one : D.Cell 1 :=
  ⟨1,one_mem _,1,one_mem _,1,one_mem _,by rw [one_mul,one_mul]⟩

theorem cell_positive (hx : x ∈ D.U) (hg : D.Cell g) : D.Cell (x*g) := by
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := hg
  exact ⟨_,D.U.mul_mem hx hu,n,hn,v,hv,by simp only [mul_assoc]⟩

variable (h : D.Laws)
include h

theorem cell_torus (hx : x ∈ D.H) (hg : D.Cell g) : D.Cell (x*g) := by
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := hg
  exact ⟨_,le_normalizer_iff.mp (D.H_normalizes_U h) _ hx _ hu,_,
    D.N.mul_mem (h.H_le hx) hn,v,hv,by simp only [mul_assoc,inv_mul_cancel_left]⟩

theorem cell_rep (i : D.simple) (hg : D.Cell g) : D.Cell ((D.rep i).val*g) := by
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := hg
  obtain ⟨w,hw,x,hx,rfl⟩ := D.factor h i hu
  obtain ⟨a,ha,m,hm,b,hb,he⟩ := D.cross h i ⟨n,hn⟩ hx
  have hs := D.reflect_rest h i (conjSub_mem _ hw)
  refine ⟨_,D.U.mul_mem hs ha,m,hm,_,D.U.mul_mem hb hv,?_⟩
  change (D.rep i).val*x*n = a*m*b at he
  rw [mul_assoc] at he
  simp only [mul_assoc]
  rw [← mul_assoc m b v,← mul_assoc a (m*b) v,← mul_assoc a m b,← he]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem cell_negative (i : D.simple) (hx : x ∈ D.X (D.neg i)) (hg : D.Cell g) :
    D.Cell (x*g) := by
  by_cases he : x = 1
  · rwa [he,one_mul]
  obtain ⟨a,ha,t,ht,b,hb,rfl⟩ := h.rank_one i x hx he
  simp only [mul_assoc]
  exact D.cell_positive (D.X_le_U (h.simple_pos i) ha) (D.cell_rep h i
    (D.cell_torus h ht (D.cell_positive (D.X_le_U (h.simple_pos i) hb) hg)))

theorem cells (gen : D.Generated) : D.Cells := by
  intro g
  have hg : g ∈ closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} := by
    rw [show closure _ = ⊤ from gen]
    exact mem_top _
  refine Subgroup.closure_induction_left (p := fun x _ => D.Cell x) D.cell_one ?_ ?_ hg
  · rintro x ⟨i,hx|hx⟩ y _ hy
    · exact D.cell_positive (D.X_le_U (h.simple_pos i) hx) hy
    exact D.cell_negative h i hx hy
  rintro x ⟨i,hx|hx⟩ y _ hy
  · exact D.cell_positive (D.X_le_U (h.simple_pos i) (inv_mem hx)) hy
  exact D.cell_negative h i (inv_mem hx) hy

theorem double_cosets (gen : D.Generated) (g : G) :
    ∃ u ∈ D.B, ∃ n ∈ D.N, ∃ v ∈ D.B, g = u*n*v := by
  obtain ⟨u,hu,n,hn,v,hv,he⟩ := D.cells h gen g
  exact ⟨u,mem_sup_left hu,n,hn,v,mem_sup_left hv,he⟩

end GI.Geck.Bruhat.Datum
