module

public import GITheory.Auxiliary.SingleExponential.Refinement.Original
public import GITheory.Auxiliary.SingleExponential.Linearization.Exact
public import GITheory.Auxiliary.SingleExponential.Linearization.Readout

@[expose] public section

/-!
# Translating a genuine solution into one matrix on both sides

The fixed first lift at the identity restores the original residue.
As later comparisons shrink either side, the two offsets continue
to identify that same original residue.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Refinement

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Components

variable {F G M : Type*} [Field F] [Group G] [Ring M] [Algebra F M] [Finite M]
    (E B : Family F G M) (u : Mˣ)
open GI.Auxiliary.SingleExponential.Linearization
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

variable {E B u}
variable {L : Layer F M} (S : L.Lifts G) (t : L.Target)
    (z : E.Origin B u L.before)
    (e : E.coeff = L.first) (b : B.coeff = L.second)
    (ht : t.u = z.target)
    (valid : ∀ a g, E.allows a (L.P g) → B.allows a (L.B g) → S.valid a g)

include e b ht valid in
theorem physical (x : (W M)ˣ) (hx : x ∈ original E B u) :
    ∃ (a : G) (g : L.motions), S.valid a g ∧ t.next g ∧
      L.image g * Units.map (bar F).toMonoidHom z.left = x := by
  obtain ⟨a,p,q,hp,hq,eq,rfl⟩ := hx
  let s : L.System G G := ⟨E,B,e,b⟩
  have hl : E.allows a (p*z.left⁻¹) :=
    (E.right z.first).mp (by rwa [inv_mul_cancel_right])
  have hr : B.allows a (q*z.right⁻¹) :=
    (B.right z.second).mp (by rwa [inv_mul_cancel_right])
  have he : p*z.left⁻¹ = q*z.right⁻¹*t.u := by
    rw [ht,eq,Family.Origin.target,← mul_assoc,← mul_assoc,inv_mul_cancel_right]
  obtain ⟨g,hg,gg,hp',_⟩ := s.physical t (a := (a,a)) hl hr he
  refine ⟨a,g,valid a g hg.1 hg.2,gg,?_⟩
  change Units.map (bar F).toMonoidHom (L.P g) * _ = _
  rw [← map_mul,hp',inv_mul_cancel_right]

variable (s : L.Section) (w : L.V) (hw : L.linear w = L.delta)
    [Finite s.augmented.ambient]

def higher (e : E.coeff = L.first) (b : B.coeff = L.second) (ht : t.u = z.target)
    (valid : ∀ a g, E.allows a (L.P g) → B.allows a (L.B g) → S.valid a g) :
    let P := (S.over s w hw).family
    Tracking P P (Layer.Lifts.initialMatrix s w) (Layer.Lifts.targetMatrix s w t)
      (original E B u) where
  right := ⟨(S.over s w hw).reader,Units.map (bar F).toMonoidHom z.left⟩
  left := ⟨(S.over s w hw).reader,Units.map (bar F).toMonoidHom z.left⟩
  covers x hx := by
    obtain ⟨a,g,hg,he,eq⟩ := physical S t z e b ht valid x hx
    let m : S.group := ⟨(a,g),hg⟩
    have hr := congrArg (fun p => p * Units.map (bar F).toMonoidHom z.left)
      ((S.over s w hw).read_unit m)
    exact ⟨_,_,_,S.matrix_pass s w hw t hg he,hr.trans eq,hr.trans eq⟩

end GI.Auxiliary.SingleExponential.Refinement
