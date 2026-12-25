module

public import GITheory.Auxiliary.SingleExponential.Central.Checks

@[expose] public section

/-!
# Exact extension on one linear orbit

The free matrices can be singular. Their original blocks determine them
uniquely, and the equations force their entire extension on all the copies.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Slices
open scoped Kronecker Matrix

variable {G X I : Type} [Group G] [Fintype X] [DecidableEq X] {π : G →* Perm X}
    {F P D T : Type} [Field F] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

namespace Coupling

variable {R : Marking π I} (C : Coupling R F D T)

variable (g : G) (L : I → Matrix P P F)

def front (i : I) := L i ⊗ₖ (C.d (R.c i g)).val

def back (z : R.Z) :=
  R.T.route C.m (R.c z.1 g) (L z.1 ⊗ₖ ((C.t (R.c z.1 g))⁻¹).valᵀ) z.2

theorem front_injective [Nonempty D] :
    Function.Injective (C.front (P := P) g) := by
  intro a b h
  funext i
  ext x y
  obtain ⟨r,s,he⟩ := Insertion.nonzero (C.d (R.c i g))
  apply mul_right_cancel₀ he
  exact congrArg (fun W : Matrix (P × D) (P × D) F => W (x,r) (y,s)) (congrFun h i)

variable [DecidableEq I]

def extension := assemble R g (C.front g L) (C.back g L)

theorem original :
    (C.extension g L).toBlocks₁₁ = moving (R.ρ.actEquiv g) (C.front g L) := rfl

theorem unique [Nonempty D] {L L' : I → Matrix P P F}
    (h : (C.extension g L).toBlocks₁₁ = (C.extension g L').toBlocks₁₁) : L = L' :=
  C.front_injective g (inj _ h)

variable [Fintype I] [Fintype P] [DecidableEq P]

theorem valid : C.Works g (C.extension g L) := by
  rw [extension,C.checks]
  intro i
  refine ⟨R.T.follows C.m (R.c i g) (L i ⊗ₖ ((C.t (R.c i g))⁻¹).valᵀ),?_,?_,?_⟩
  · unfold Commutes back
    dsimp only
    rw [Cut.Atlas.route_finish,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp
  · unfold Commutes back
    dsimp only
    rw [Cut.Atlas.route_finish,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp
  · unfold back front
    dsimp only
    rw [Cut.Atlas.route_start,C.product]
    exact (Insertion.lifts (C.d (R.c i g)) (C.t (R.c i g)) (L i)).symm

variable [Nonempty D] [Nonempty T]

theorem form (A : I → Matrix (P × D) (P × D) F)
    (B : R.Z → Matrix (Fiber P D T) (Fiber P D T) F)
    (h : C.Works g (assemble R g A B)) :
    ∃ L : I → Matrix P P F, A = C.front g L ∧ B = C.back g L := by
  have localForm (i : I) : ∃ U : Matrix P P F,
      A i = U ⊗ₖ (C.d (R.c i g)).val ∧
      ∀ j, B (i,j) = R.T.route C.m (R.c i g) (U ⊗ₖ ((C.t (R.c i g))⁻¹).valᵀ) j := by
    obtain ⟨he,hg,hr,hc⟩ := (C.checks _ _ _).mp h i
    obtain ⟨U,hU⟩ := R.T.forced C.m C.e (R.c i g) (fun j => B (i,j)) he hg hr
    have hu (j : R.T.J) : B (i,j) = R.T.route C.m (R.c i g) U j := congrFun hU j
    rw [hu,Cut.Atlas.route_start,C.product] at hc
    obtain ⟨V,hV,hv⟩ := Insertion.forced (A i) U (C.d (R.c i g)) (C.t (R.c i g)) hc.symm
    exact ⟨V,hV,fun j => by rw [hu,hv]⟩
  choose L hL hl using localForm
  exact ⟨L,funext hL,funext fun z => hl z.1 z.2⟩

theorem solutions (S : Matrix (Total R P D T) (Total R P D T) F) :
    C.Works g S ↔ ∃ L : I → Matrix P P F, S = C.extension g L := by
  constructor
  · intro h
    obtain ⟨A,B,rfl⟩ := C.split h
    obtain ⟨L,rfl,rfl⟩ := C.form _ _ _ h
    exact ⟨L,rfl⟩
  rintro ⟨L,rfl⟩
  exact C.valid _ _

end Coupling
end GI.Auxiliary.SingleExponential.Central
