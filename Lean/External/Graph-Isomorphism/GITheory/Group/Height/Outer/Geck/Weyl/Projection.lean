module

public import GITheory.Group.Height.Outer.Geck.Weyl.Monomial
public import GITheory.Group.Height.Outer.Geck.Positive.Chamber

@[expose] public section

/-!
# Projection from the monomial subgroup to the Weyl group

A matrix in the monomial subgroup has a unique Weyl action by the
chamber criterion. Every simple reflection is realized. Its kernel is
viewed inside the original linear group.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K]

theorem Moves.unique {w v : P.weylGroup} {g : Rep b K} (h : Moves w g) (h' : Moves v g) :
    w = v := weylGroupToPerm_injective b (h.perm_eq h')

def weylHom (b : P.Base) (K : Type*) [Field K] : monomial b K →* P.weylGroup where
  toFun g := (monomial_moves g.property).choose
  map_one' := (monomial_moves (monomial b K).one_mem).choose_spec.unique Moves.one
  map_mul' g h := (monomial_moves ((monomial b K).mul_mem g.property h.property)).choose_spec.unique
    ((monomial_moves g.property).choose_spec.mul (monomial_moves h.property).choose_spec)

theorem moves_of_mem (g : monomial b K) : Moves (weylHom b K g) g.val :=
  (monomial_moves g.property).choose_spec

theorem weylHom_weyl (i : b.support) (c : Kˣ) :
    weylHom b K ⟨weyl i c,weyl_mem_monomial i c⟩ = weylGroup.ofIdx P i :=
  (moves_of_mem _).unique (weyl_moves i c)

theorem weylHom_torus (i : b.support) (c : Kˣ) :
    weylHom b K ⟨torus i c,torus_mem_monomial i c⟩ = 1 :=
  (moves_of_mem _).unique (torus_moves i c)

theorem weylHom_surjective (b : P.Base) (K : Type*) [Field K] :
    Function.Surjective (weylHom b K) := by
  intro w
  induction w using weyl_induction_right b with
  | one => exact ⟨1,map_one _⟩
  | step i w hw =>
    obtain ⟨g,rfl⟩ := hw
    exact ⟨g * ⟨_,weyl_mem_monomial i 1⟩,by rw [map_mul,weylHom_weyl]⟩

def diagonal (b : P.Base) (K : Type*) [Field K] : Subgroup (Rep b K) where
  carrier := {g | g ∈ monomial b K ∧ Moves 1 g}
  one_mem' := ⟨(monomial b K).one_mem,Moves.one⟩
  mul_mem' := by
    rintro _ _ ⟨hg,hw⟩ ⟨hh,hv⟩
    exact ⟨(monomial b K).mul_mem hg hh,by simpa using hw.mul hv⟩
  inv_mem' := by
    rintro _ ⟨hg,hw⟩
    exact ⟨(monomial b K).inv_mem hg,by simpa using hw.inv⟩

theorem diagonal_le_monomial (b : P.Base) (K : Type*) [Field K] :
    diagonal b K ≤ monomial b K := fun _ h => h.1

theorem torus_mem_diagonal (i : b.support) (c : Kˣ) : torus i c ∈ diagonal b K :=
  ⟨torus_mem_monomial i c,torus_moves i c⟩

theorem mem_diagonal_iff (g : monomial b K) :
    g.val ∈ diagonal b K ↔ weylHom b K g = 1 := by
  constructor
  · exact fun h => (moves_of_mem g).unique h.2
  · exact fun he => ⟨g.property,he ▸ moves_of_mem g⟩

theorem monomial_normalizes_diagonal (b : P.Base) (K : Type*) [Field K] :
    monomial b K ≤ Subgroup.normalizer (diagonal b K : Set (Rep b K)) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg h hh
  have he := moves_of_mem (⟨g,hg⟩ : monomial b K)
  refine ⟨(monomial b K).mul_mem ((monomial b K).mul_mem hg hh.1)
    ((monomial b K).inv_mem hg),?_⟩
  simpa using (he.mul hh.2).mul he.inv

end GI.Geck.Bruhat
end
