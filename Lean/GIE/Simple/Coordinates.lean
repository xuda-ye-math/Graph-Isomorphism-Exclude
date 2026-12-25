module

public import GIE.Orbits.PairTest
public import GITheory.Table.Label.Moving
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-! # Coordinates and the intersection with the supplemented layer -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}

abbrev lowImage (q : Gap) : q.U →* q.mainFactor := q.proj.subgroupMap q.U

theorem onto (q : Gap) : Function.Surjective q.lowImage := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

abbrev overlap (q : Gap) := q.J.subgroupOf q.U

theorem overlap_normal (v : q.overlap.Normal) : q.split := by
  have norm : (q.J ⊓ q.U).Normal := by
    constructor
    intro x hx g
    have hU : g*x*g⁻¹ ∈ q.U := (inferInstance : q.U.Normal).conj_mem x hx.2 g
    refine ⟨?_,hU⟩
    change g*x*g⁻¹ ∈ q.J
    obtain ⟨p,u,y,w,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g ∈ q.P ⊔ q.U by rw [q.supplement]; exact Subgroup.mem_top g)
    have e : y*x*y⁻¹ ∈ q.J := v.conj_mem ⟨x,hx.2⟩ hx.1 ⟨y,w⟩
    have j : p ∈ q.J := (show q.P ≤ q.J from le_sup_left) u
    simpa only [mul_inv_rev,mul_assoc] using q.J.mul_mem (q.J.mul_mem j e) (q.J.inv_mem j)
  rcases q.chief.gap _ norm (le_inf le_sup_right q.chief.strict.le) inf_le_right with e|e
  · exact (inf_le_inf_right _ (show q.P ≤ q.J from le_sup_left)).trans e.le
  · have v : q.U ≤ q.J := inf_eq_right.mp e
    exact (q.incomplete (top_unique (q.supplement.ge.trans (sup_le le_sup_left v)))).elim

abbrev Chart (q : Gap) (r : ℕ) (T : Type) [Group T] :=
  q.mainFactor ≃* (Fin r → T)

namespace Chart

variable (c : Chart q r T)

def coeff : q.U →* (Fin r → T) := c.toMonoidHom.comp q.lowImage

theorem onto : Function.Surjective (coeff c) := c.surjective.comp q.onto

def proj (i : Fin r) : q.overlap →* T :=
  (Pi.evalMonoidHom (fun _ => T) i).comp ((coeff c).comp q.overlap.subtype)

def action : q.R →* MulAut (Fin r → T) :=
  letI := ChiefStep.section_normal (B := q.B) (U := q.U)
  (GI.Simple.conjugation c).comp q.proj

theorem inner (x : q.U) : action c x.val = MulAut.conj (coeff c x) := by
  let := ChiefStep.section_normal (B := q.B) (U := q.U)
  exact GI.Simple.conjugation_inner c (q.lowImage x)

theorem kernel {x : q.R} (h : x ∈ q.B) : action c x = 1 := by
  unfold action
  rw [MonoidHom.comp_apply,show q.proj x = 1 from QuotientGroup.eq_one_iff _ |>.mpr h,map_one]

theorem coeff_eq {x y : q.U} (h : coeff c x = coeff c y) : x.val⁻¹ * y.val ∈ q.B :=
  q.proj_eq.mp (congrArg Subtype.val (c.injective h))

def rotated (g : q.R) (hg : g ∈ q.P) (x : q.overlap) : q.overlap :=
  ⟨⟨g*x.val.val*g⁻¹,(inferInstance : q.U.Normal).conj_mem _ x.val.property g⟩,by
    have j : g ∈ q.J := (show q.P ≤ q.J from le_sup_left) hg
    exact q.J.mul_mem (q.J.mul_mem j x.property) (q.J.inv_mem j)⟩

theorem rotate (g : q.R) (hg : g ∈ q.P) (x : q.overlap) :
    coeff c (rotated g hg x).val = action c g (coeff c x.val) := by
  let := ChiefStep.section_normal (B := q.B) (U := q.U)
  change c _ = GI.Simple.conjugation c (q.proj g) (c _)
  rw [GI.Simple.conjugation_apply,c.symm_apply_apply]
  apply congrArg c
  apply Subtype.ext
  change q.proj (g*x.val.val*g⁻¹) = q.proj g * q.proj x.val.val * (q.proj g)⁻¹
  rw [map_mul,map_mul,map_inv]

end Chart

end GIE.Descent.Gap
