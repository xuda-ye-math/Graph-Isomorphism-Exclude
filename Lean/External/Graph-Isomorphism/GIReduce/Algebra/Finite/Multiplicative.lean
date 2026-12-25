module

public import GIReduce.Algebra.Finite.ScalarLift
public import GITheory.Algebra.Finite.ScalarKernel
public import GITheory.Group.Maps.Normal

@[expose] public section

/-!
# A2 multiplicative preimages on a permutation cover

The procedure sees only a faithful permutation action, its point list,
paired generators with their images, and the target. The proof uses the
homomorphism on the entire group to check that the returned generators and
representative describe the complete fiber. The scalar image can be trivial.
-/

namespace GI.FiniteAlgebra.Transport

variable {G H X : Type*} [Group G] [DecidableEq G]
  [CommGroup H] [DecidableEq H] [Fintype X] [DecidableEq X]
  (ρ : RightAction G X) (xs : List X) (ps : List (G × H)) (y : H)

def multiplicative : Option (GeneratorCoset G) :=
  let s := Fintype.card X
  let t := imageOrder s ps
  if y ^ t = 1 then
    let a := imagePair s ps
    let lift := scalarLift s t a
    let rs := relations ps a.1 t lift
    some ⟨NormalList.compute ρ xs (ps.map Prod.fst) rs, lift y⟩
  else none

variable (hρ : Function.Injective ρ.toPerm) (hx : ∀ x, x ∈ xs)
include hρ hx

theorem multiplicative_length {a : GeneratorCoset G} (ha : multiplicative ρ xs ps y = some a) :
    a.generators.length ≤ Nat.card X * Nat.card X := by
  simp only [multiplicative] at ha
  split at ha
  · cases ha
    exact NormalList.length_le ρ xs _ _ hρ hx _
  · contradiction

theorem multiplicative_correct [Finite H] [IsCyclic H] (χ : G →* H)
    (hp : ∀ z ∈ ps, χ z.1 = z.2) (hg : listGroup (ps.map Prod.fst) = ⊤) :
    answers (multiplicative ρ xs ps y) = {g | χ g = y} := by
  let s := Fintype.card X
  let t := imageOrder s ps
  let a := imagePair s ps
  let lift := scalarLift s t a
  have hb := pow_bound ρ hρ χ
  have ht : orderOf a.2 = t := imagePair_order s ps χ hp hb
  have ha : χ a.1 = a.2 := imagePair_maps s ps χ hp
  have hd := imageOrder_dvd s ps χ hp hb
  have hall : ∀ g, χ g ^ t = 1 := imageOrder_annihilates s ps χ hp hb hg
  have hL (z : H) (hz : z ^ t = 1) : χ (lift z) = z :=
    scalarLift_correct a χ ha ht z hz hd
  simp only [multiplicative]
  split
  next hy =>
    apply fiber_eq χ _ _ _ _ (hL y hy)
    rw [NormalList.correct ρ xs _ _ hρ hx hg]
    apply relations_correct ps a.1 t lift χ hp hg (by rwa [ha]) _ (scalarLift_mem s t a)
    intro z hz
    exact hL z.2 (by rw [← hp z hz]; exact hall _)
  next hy =>
    ext g
    exact iff_of_false (fun hn => hn) (fun he => hy (he ▸ hall g))

theorem scalar_correct {K : Type*} [Field K] [DecidableEq K] [Finite K]
    (χ : G →* Kˣ) (pairs : List (G × Kˣ)) (z : Kˣ)
    (hp : ∀ w ∈ pairs, χ w.1 = w.2) (hg : listGroup (pairs.map Prod.fst) = ⊤) :
    answers (multiplicative ρ xs pairs z) = {g | χ g = z} :=
  multiplicative_correct ρ xs pairs z hρ hx χ hp hg

end GI.FiniteAlgebra.Transport
