module

public import GIReduce.Table.Fixed.Estimates.Radical.Correction

@[expose] public section

/-!
# Natural factors and orientation points in the mixed action
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.ChiefStep GI.Tables.Label GI.Tables.Label.Decode

variable {d k l a r v : ℕ} {x : ImageTask d k} {B U : Node x}
    (τ : RightAction x.P (Fin l)) (hb : B.group ≤ τ.toPerm.ker) (i : Fin l)

def Correcting.natural [IsSimpleGroup (Alt v)] [Group.IsPerfect (Alt v)]
    (f : sectionGroup B.group U.group ≃* (Fin r → Alt v)) (hv : 7 ≤ v) (hd : v ≤ d) :
    Correcting τ i B U a r := by
  let δ := conjugation (B := B) (U := U) f
  let M := row (U := U) τ hb i f
  let A : Marking x.P := ⟨r*v,r,Letters.points hv δ,Letters.parents hv δ,Letters.layer hv δ,
    Marks.marked M⟩
  let E : Marking x.P := ⟨r*2,r,Letters.signed hv δ,Letters.parents hv δ,
    Letters.orientations hv δ,Finset.univ⟩
  refine {
    toMarking := A.join E
    degree := ?_
    clusters := (two_mul r).ge
    stable := ?_
    detect := ?_
    valid := ?_ }
  · change r * v + r * 2 ≤ _
    rw [← Nat.mul_add]
    have h := hd.trans ((Nat.le_add_right _ 2).trans (Scales.mk d).degree_le_P)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (h.trans (Nat.le_self_pow (by unfold sparseExponent; omega) _)) _)
  · apply Marking.stable
    · exact preserves_of_act (fun g hg => Marks.stable M hv δ g
        (row_stable (U := U) τ hb i f g hg))
    · exact preserves_of_act fun _ _ _ _ => Finset.mem_univ _
  · intro g hg
    have hh := A.split E g hg
    have hz : g ∈ (Letters.signed hv δ).toPerm.ker :=
      (RightAction.ker_iff_fixed _ _).mpr fun y =>
        (RightAction.mem_atPoints _ _ _).mp hh.2 y (Finset.mem_univ _)
    obtain ⟨y,hy,he⟩ := Letters.detects hv δ M g hz hh.1
    exact correction (U := U) τ hb i f g y hy he
  intro u _ hu
  apply Marking.admissible
  · intro j
    exact Or.inr ⟨(Letters.short hv δ j).trans hd,
      (Marks.thin M (row_index (U := U) τ hb i f) j).trans hu⟩
  intro j
  have hl := Letters.two_points hv δ j
  have hz : (E.active.filter fun y => E.layer.parent y = j).card ≤ 2 := by
    rw [Layer.fiber_length] at hl
    exact hl
  exact Or.inr ⟨hl.trans (by omega),hz.trans (by omega)⟩

def Column.correct (hd : 5 ≤ d) (c : Column B a) : Correcting τ i B c.upper a c.count := by
  unfold count
  cases c.chart with
  | numbered z h =>
    exact Correcting.numbered τ i z.coordinates z.number
      (c.step.context.embeds z.coordinates z.positive) h
  | letters z =>
    letI : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
    letI : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
    exact Correcting.natural τ hb i z.coordinates z.large (z.degree hd)

end GI.Tables.Fixed.Radical
