module

public import GIReduce.Table.Fixed.Joint.Conjugate
public import GITheory.Table.Label.Marks

@[expose] public section

/-!
# The row stabilizer in simple coordinates

The lower normal subgroup fixes every row. This makes it possible
to test membership in each factor stabilizer by a single row action.
Each such subgroup has index bounded by the length of the ambient
row list. No enumeration of the direct power is required.
-/

namespace GI.Tables.Fixed.Joint.Section

open GI.ChiefStep GI.Simple

theorem index_bound {H : Type} [Group H] {n : ℕ}
    (ρ : RightAction H (Fin n)) (z : Fin n) : (ρ.stabilizer z).index ≤ n := by
  let := MulAction.compHom (Fin n) ρ.toPerm
  have he : ρ.stabilizer z = MulAction.stabilizer H z := by
    ext g
    exact ρ.act_eq_iff z z g
  rw [he,MulAction.index_stabilizer]
  exact (Set.ncard_le_card _).trans (Nat.card_fin n).le

variable {H T : Type} [Group H] [Group T] {s d a : ℕ}
    (x : Section d s H) (f : sectionGroup x.B x.U ≃* (Fin a → T))

def bar : RightAction (H ⧸ x.B) (Fin x.n) :=
  RightAction.ofPerm (QuotientGroup.lift x.B x.source.toPerm x.kernel)

theorem bar_act (z : Fin x.n) (g : H) :
    x.bar.act z (QuotientGroup.mk' x.B g) = x.source.act z g :=
  x.source.inv_toPerm_apply g z

abbrev row := x.children.atRow x.origin

theorem row_act (g : x.acting) : x.source.act x.row g.val = x.row ↔ g ∈ x.L := by
  change x.source.act (x.children.atRow x.origin) g.val = _ ↔
    x.children.action.act x.origin g = x.origin
  change (x.source.comap x.acting.subtype).act (x.children.atRow x.origin) g = _ ↔ _
  rw [← x.children.equivariant]
  exact x.children.injective.eq_iff

def M := (Simple.powerAction x.bar f).stabilizer x.row

instance : DecidablePred (· ∈ x.M f) :=
  fun y => inferInstanceAs (Decidable ((Simple.powerAction x.bar f).act x.row y = x.row))

theorem code_mem (g : x.acting) (hg : g ∈ x.D) :
    f (x.code g hg) ∈ x.M f ↔ g ∈ x.L := by
  change x.bar.act x.row (f.symm (f (x.code g hg))).val = x.row ↔ _
  rw [f.symm_apply_apply]
  exact (x.bar_act x.row g.val).congr_left.trans (x.row_act g)

theorem M_stable (g : x.acting) (hg : g ∈ x.L) (y : Fin a → T) :
    y ∈ x.M f ↔ x.conjugation f g⁻¹ y ∈ x.M f := by
  let k := QuotientGroup.mk' x.B g⁻¹.val
  let w := x.bar.actEquiv k⁻¹
  have hw : w x.row = x.row := by
    change x.bar.act x.row (QuotientGroup.mk' x.B g⁻¹.val)⁻¹ = _
    rw [Subgroup.coe_inv,map_inv,inv_inv,x.bar_act]
    exact (x.row_act g).mpr hg
  have he := Simple.conjugation_intertwines x.bar f k x.row y
  change w _ = (Simple.powerAction x.bar f).act (w x.row) (x.conjugation f g⁻¹ y) at he
  rw [hw] at he
  change (Simple.powerAction x.bar f).act x.row y = x.row ↔
    (Simple.powerAction x.bar f).act x.row (x.conjugation f g⁻¹ y) = x.row
  rw [← he]
  exact w.injective.eq_iff.symm.trans (congrArg (fun z => w _ = z) hw).to_iff

theorem coordinate_index {v : ℕ}
    (e : sectionGroup x.B x.U ≃* (Fin a → Label.Decode.Alt v)) (i : Fin a) :
    (Label.Marks.piece (x.M e) i).index ≤ x.n :=
  index_bound ((Simple.powerAction x.bar e).comap (Label.Factors.single i)) x.row

end GI.Tables.Fixed.Joint.Section
