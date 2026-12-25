module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Equation
public import GITheory.Auxiliary.SingleExponential.Components.Fixed

@[expose] public section

/-!
# A semisimple comparison on the entire first quotient

The two coefficient images are semisimple by the two span certificates
in the record. Their bases are obtained by applying the quotient map
and shortening the resulting rows. The current dimension bounds all
three bases.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM.Equation

open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Components GI.Auxiliary.Common.Regular Module

variable (k : Equation) (r : k.Ready)

abbrev residueRing := W (↥r.1)
abbrev reduction := bar (M := ↥r.1) k.F
abbrev residueBasis := Computed.semisimple r.2.val.current.2 k.d
abbrev leftImage := Computed.image (k.reduction r) (k.residueBasis r).2
  (r.2.val.firstBasis k.d).2
abbrev rightImage := Computed.image (k.reduction r) (k.residueBasis r).2
  (r.2.val.secondBasis k.d).2

theorem residueBound : (k.residueBasis r).1 ≤ k.t :=
  (Computed.semisimple_size _ _).trans r.2.val.width

theorem imageBounds : (k.leftImage r).1 ≤ (k.residueBasis r).1 ∧
    (k.rightImage r).1 ≤ (k.residueBasis r).1 :=
  ⟨Computed.image_size _ _ _,Computed.image_size _ _ _⟩

theorem residueFinite : Finite (k.residueRing r) :=
  Finite.of_surjective _ (bar_surjective (F := k.F))

theorem residueSimple : IsSemisimpleRing (k.residueRing r) := by
  let _ := Module.Finite.of_basis r.2.val.current.2
  let _ := IsArtinianRing.of_finite k.F (↥r.1)
  infer_instance

theorem imageLeft : IsSemisimpleRing ((k.leftFamily r).map (k.reduction r)).coeff := by
  let _ := k.residueFinite r
  let _ := k.residueSimple r
  exact ((r.2.val.spans k.d r.2.property).1.image (k.reduction r) bar_surjective).semisimple

theorem imageRight : IsSemisimpleRing ((k.rightFamily r).map (k.reduction r)).coeff := by
  let _ := k.residueFinite r
  let _ := k.residueSimple r
  exact ((r.2.val.spans k.d r.2.property).2.image (k.reduction r) bar_surjective).semisimple

def firstLevel (a : k.G × k.H) :=
  (k.leftFamily r).congruent (k.rightFamily r) (k.reduction r) (k.targetUnit r) a

theorem residueRequired (a : k.G × k.H) (h : a ∈ k.T) : k.firstLevel r a :=
  (k.leftFamily r).necessary _ _ ((r.2.val.translates k.d a).mp h)

variable {K : Type} [Group K] (E B : Family k.F K r.1)

def residueSet : Set K := solutions (E.map (k.reduction r)) (B.map (k.reduction r))
  1 (k.reduction r (k.targetUnit r).val)

theorem residueSet_iff (a : k.G × k.H) (g : K)
    (e : ∀ v, E.allows g v ↔ (k.leftFamily r).allows a.1 v)
    (b : ∀ v, B.allows g v ↔ (k.rightFamily r).allows a.2 v) :
    g ∈ k.residueSet r E B ↔ k.firstLevel r a := by
  let _ := k.residueFinite r
  have h : (E.map (k.reduction r)).equation (B.map (k.reduction r))
      (Units.map (k.reduction r).toMonoidHom (k.targetUnit r)) (g,g) ↔
      k.firstLevel r a := by
    rw [← E.image]
    simp only [firstLevel,Family.congruent,e,b]
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨p,v,hp,hv,he⟩
    rw [one_mul] at he
    have eq : p = v * Units.map (k.reduction r).toMonoidHom (k.targetUnit r) := Units.ext he
    exact ⟨p,hp,by rw [eq,mul_inv_cancel_right]; exact hv⟩
  · rintro ⟨p,hp,hv⟩
    refine ⟨p,_,hp,hv,?_⟩
    rw [one_mul]
    exact (congrArg Units.val (inv_mul_cancel_right p
      (Units.map (k.reduction r).toMonoidHom (k.targetUnit r)))).symm

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM.Equation
