module

public import GITheory.Auxiliary.SingleExponential.Central.Loop
public import GITheory.Auxiliary.SingleExponential.Central.Marking

@[expose] public section

/-!
# Repeating a label over a field-fixed refinement

Coordinates at each lifted label are read through a transport from one
origin. Over an original label the repeated coordinates agree after this
transport. The comparison is valid for each lifted label separately.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable (P : Prescription F G I)
variable {X J : Type} [Fintype X] [DecidableEq X] {π : G →* Equiv.Perm X}

theorem Fits.relabel {P : Prescription F G I} {i j : I} {g h : G} {a : P.ρ.act i g = j}
    {V : P.Block i →ₗ[F] P.Block j} (v : P.Fits a V) (b : P.ρ.act i h = j) (e : g = h) :
    P.Fits b V := by subst h; exact v

structure Expansion (π : G →* Equiv.Perm X) (J : Type) where
  R : Marking π J
  B : P.Loop R.K
  label : J → I
  onto : Function.Surjective label
  step : ∀ z g, P.ρ.act (label z) g = label (R.ρ.act z g)
  t : J → G
  route : ∀ z, P.ρ.act B.i (t z) = label z
  ratio : ∀ z g, B.lift (R.c z g) = t z * g * (t (R.ρ.act z g))⁻¹

namespace Expansion

variable {P : Prescription F G I} (E : P.Expansion π J)

abbrev Z := J × P.Axes E.B.i
abbrev D := Fin (P.p E.B.i)
abbrev Space := E.Z → E.B.L
abbrev change (z : J) := P.travel (E.route z)

def copies : P.W →ₗ[F] E.Space where
  toFun w x := (E.change x.1).symm (w (E.label x.1)) x.2
  map_add' w w' := funext fun x => by simp
  map_smul' c w := funext fun x => by simp

def part (y : E.Space) (z : J) : P.Block E.B.i := fun x => y (z,x)

theorem part_read (w : P.W) (z : J) :
    E.part (E.copies w) z = (E.change z).symm (w (E.label z)) := rfl

theorem read_onto (z : J) : Function.Surjective (fun w => E.part (E.copies w) z) := by
  classical
  intro v
  refine ⟨Pi.single (E.label z) (E.change z v),?_⟩
  dsimp only
  rw [part_read,Pi.single_eq_same,LinearEquiv.symm_apply_apply]

theorem transfer (z : J) (g : G)
    {V : P.Block (E.label z) →ₗ[F] P.Block (E.label (E.R.ρ.act z g))}
    (h : P.Fits (E.step z g) V) :
    P.Fits (E.B.fixed (E.R.c z g)) ((E.change (E.R.ρ.act z g)).symm.toLinearMap.comp
      (V.comp (E.change z).toLinearMap)) :=
  (P.join _ _ (P.join _ _ (P.forward (E.route z)) h)
    (P.backward (E.route (E.R.ρ.act z g)))).relabel _ (E.ratio z g).symm

theorem restore (z : J) (g : G) {V : End F (P.Block E.B.i)}
    (h : P.Fits (E.B.fixed (E.R.c z g)) V) :
    P.Fits (E.step z g) ((E.change (E.R.ρ.act z g)).toLinearMap.comp
      (V.comp (E.change z).symm.toLinearMap)) := by
  apply (P.join _ _ (P.join _ _ (P.backward (E.route z)) h)
    (P.forward (E.route (E.R.ρ.act z g)))).relabel
  rw [E.ratio]
  simp [mul_assoc]

theorem criterion (g : G) (S : End F P.W) :
    P.Allowed g S ↔ ∀ z, ∃ A : P.Free E.B.i E.B.i, ∀ w,
      E.part (E.copies (S w)) (E.R.ρ.act z g) = E.part (E.copies w) z ᵥ*
        (A ⊗ₖ (E.B.matrix (E.R.c z g)).val) := by
  rw [P.criterion]
  constructor
  · intro h z
    obtain ⟨V,hv,he⟩ := h _ _ (E.step z g)
    obtain ⟨A,hA⟩ := E.transfer z g hv
    refine ⟨A,fun w => ?_⟩
    rw [← E.B.ordinary,← hA,part_read,part_read,he]
    simp
  intro h i j e
  obtain ⟨z,rfl⟩ := E.onto i
  have hj := e.symm.trans (E.step z g)
  revert e
  subst j
  intro e
  obtain ⟨A,hA⟩ := h z
  refine ⟨_,E.restore z g (V := P.tensor (E.B.fixed (E.R.c z g)) A) ⟨A,rfl⟩,fun w => ?_⟩
  have he := hA w
  rw [part_read,part_read,← E.B.ordinary] at he
  exact (LinearEquiv.symm_apply_eq _).mp he

end Expansion

end Prescription
end GI.Auxiliary.SingleExponential.Central
