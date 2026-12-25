module

public import GITheory.Group.Height.Outer.PSL.Field.Star

@[expose] public section

/-!
# Coordinates on the root stabilizer

The stabilizer acts additively on the parameter of each root. These
actions jointly determine each automorphism by elementary generation.
The commutator of two composable roots records coefficient multiplication.
-/

noncomputable section

namespace GI.Height.OuterBudget.Projective

open scoped MatrixGroups

variable {n : ℕ} {F : Type*} [Field F] {i j k : Fin (n+3)}

theorem root_ext {e f : MulAut PSL(n+3,F)}
    (h : ∀ i j : Fin (n+3), ∀ hij : i ≠ j, ∀ a : F, e (root hij a) = f (root hij a)) :
    e = f := by
  apply MulEquiv.ext
  intro z
  obtain ⟨m,rfl⟩ := LinearRoot.proj_surj z
  let p := LinearRoot.proj (Fin (n+3)) F
  let H := (e.toMonoidHom.comp p).eqLocus (f.toMonoidHom.comp p)
  exact LinearRoot.generate H h m

variable [Finite F]

def coordinateAction (e : MulAut PSL(n+3,F)) (he : Preserves e) (hij : i ≠ j) : F ≃+ F :=
  let f := fun x => Classical.choose (he i j hij x)
  have hf (x) : e (root hij x) = root hij (f x) := Classical.choose_spec (he i j hij x)
  have hi : Function.Injective f := fun _ _ hxy =>
    root_injective hij (e.injective ((hf _).trans ((congrArg (root hij) hxy).trans (hf _).symm)))
  { toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    map_add' := by
      intro x y
      apply root_injective hij
      change root hij (f (x+y)) = root hij (f x + f y)
      rw [← hf,root_add,map_mul,hf,hf,root_add] }

def stabilizer (n : ℕ) (F : Type*) [Field F] [Finite F] : Subgroup (MulAut PSL(n+3,F)) where
  carrier := {e | Preserves e}
  one_mem' := fun _ _ _ a => ⟨a,rfl⟩
  mul_mem' := by
    intro e f he hf i j hij a
    obtain ⟨b,hb⟩ := hf i j hij a
    obtain ⟨c,hc⟩ := he i j hij b
    exact ⟨c,(congrArg e hb).trans hc⟩
  inv_mem' := by
    intro e he i j hij a
    obtain ⟨b,rfl⟩ := (coordinateAction e he hij).surjective a
    refine ⟨b,?_⟩
    have hb : e (root hij b) = root hij (coordinateAction e he hij b) :=
      Classical.choose_spec (he i j hij b)
    rw [← hb,MulAut.inv_apply,e.symm_apply_apply]

def coord (e : stabilizer n F) (hij : i ≠ j) : F ≃+ F :=
  coordinateAction e.val e.property hij

theorem on_root (e : stabilizer n F) (hij : i ≠ j) (a : F) :
    e.val (root hij a) = root hij (coord e hij a) :=
  Classical.choose_spec (e.property i j hij a)

theorem coord_ext {e f : stabilizer n F}
    (h : ∀ i j : Fin (n+3), ∀ hij : i ≠ j, ∀ a : F, coord e hij a = coord f hij a) :
    e = f := by
  apply Subtype.ext
  apply root_ext
  intro i j hij a
  rw [on_root,on_root,h]

theorem coord_mul (e f : stabilizer n F) (hij : i ≠ j) (x : F) :
    coord (e*f) hij x = coord e hij (coord f hij x) := by
  apply root_injective hij
  rw [← on_root,← on_root,← on_root]
  rfl

theorem coord_product (e : stabilizer n F) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j)
    (a b : F) : coord e hij (a*b) = coord e hik a * coord e hkj b := by
  apply root_injective hij
  rw [← on_root,← root_commutator hik hkj hij,map_commutatorElement,
    on_root,on_root,root_commutator _ _ hij]

theorem coord_one_ne (e : stabilizer n F) (hij : i ≠ j) : coord e hij 1 ≠ 0 :=
  fun h => one_ne_zero ((coord e hij).injective (h.trans (map_zero (coord e hij)).symm))

end GI.Height.OuterBudget.Projective
