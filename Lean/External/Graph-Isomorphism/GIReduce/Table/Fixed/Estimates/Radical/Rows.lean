module

public import GIReduce.Table.Fixed.Estimates.Radical.Structure
public import GITheory.Table.Label.Orientation

@[expose] public section

/-!
# Correcting a marked element by a row stabilizer

Work with any action trivial on the lower node. This gives an
effective action of the quotient. If an element acts on a column
by an inner automorphism from its row stabilizer, an element of the
upper node already realizes this action and fixes the row.
-/

namespace GI.Tables.Fixed.Radical

open GI.ChiefStep GI.Tables.Label

variable {d k n : ℕ} {x : ImageTask d k} {B U : Node x}
    (τ : RightAction x.P (Fin n)) (hb : B.group ≤ τ.toPerm.ker) (i : Fin n)

def bar : RightAction (x.P ⧸ B.group) (Fin n) :=
  RightAction.ofPerm (QuotientGroup.lift B.group τ.toPerm hb)

theorem bar_act (g : x.P) :
    (bar τ hb).act i (QuotientGroup.mk' B.group g) = τ.act i g :=
  τ.inv_toPerm_apply g i

variable {T : Type} [Group T] (e : sectionGroup B.group U.group ≃* T)

def row := (Simple.powerAction (bar τ hb) e).stabilizer i

instance : DecidablePred (· ∈ row (U := U) τ hb i e) :=
  fun y => inferInstanceAs (Decidable ((Simple.powerAction (bar τ hb) e).act i y = i))

theorem row_stable (g : x.P) (hg : g ∈ τ.stabilizer i) (y : T) :
    y ∈ row (U := U) τ hb i e ↔
      conjugation (B := B) (U := U) e g⁻¹ y ∈ row (U := U) τ hb i e := by
  have := section_normal (B := B.group) (U := U.group)
  let t := QuotientGroup.mk' B.group g⁻¹
  have ht : (bar τ hb).act i t = i := by
    rw [show t = _ from rfl,bar_act]
    exact (τ.act_eq_iff i i g).mp hg
  have hi : (bar τ hb).act i t⁻¹ = i := by
    change (bar τ hb).act i (QuotientGroup.mk' B.group g⁻¹)⁻¹ = i
    rw [map_inv,inv_inv,bar_act]
    exact hg
  change (bar τ hb).act i (e.symm y).val = i ↔
    (bar τ hb).act i (e.symm (Simple.conjugation e t y)).val = i
  rw [Simple.conjugation_apply,e.symm_apply_apply,MulAut.conjNormal_apply,
    RightAction.act_mul,RightAction.act_mul,ht]
  exact ((bar τ hb).actEquiv t⁻¹).injective.eq_iff.symm.trans
    (congrArg (fun z => (bar τ hb).act ((bar τ hb).act i (e.symm y).val) t⁻¹ = z) hi).to_iff

theorem correction (g : x.P) (y : T) (hy : y ∈ row (U := U) τ hb i e)
    (he : conjugation (B := B) (U := U) e g = MulAut.conj y) :
    ∃ u ∈ U.group, u ∈ τ.stabilizer i ∧ u⁻¹ * g ∈ centralizer B.group U.group := by
  have := section_normal (B := B.group) (U := U.group)
  obtain ⟨u,hu,hq⟩ := (e.symm y).property
  refine ⟨u,hu,?_,?_⟩
  · change τ.act i u = i
    rw [← bar_act τ hb i,hq]
    exact hy
  have hm : conjugation (B := B) (U := U) e u = MulAut.conj y := by
    change Simple.conjugation e (QuotientGroup.mk' B.group u) = _
    rw [hq,Simple.conjugation_inner,e.apply_symm_apply]
  rw [← kernel (B := B) (U := U) e,MonoidHom.mem_ker,map_mul,map_inv,hm,he,inv_mul_cancel]

theorem row_index {v r : ℕ} (f : sectionGroup B.group U.group ≃* (Fin r → Decode.Alt v))
    (j : Fin r) : (Marks.piece (row (U := U) τ hb i f) j).index ≤ n :=
  Joint.Section.index_bound ((Simple.powerAction (bar τ hb) f).comap (Factors.single j)) i

end GI.Tables.Fixed.Radical
