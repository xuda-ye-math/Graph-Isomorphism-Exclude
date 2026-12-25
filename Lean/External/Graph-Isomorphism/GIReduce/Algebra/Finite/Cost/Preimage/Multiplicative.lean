module

public import GIReduce.Algebra.Finite.Cost.Preimage.Relations

@[expose] public section

/-!
# Charged multiplicative preimages

The dialogue computes all group operations outside one normal closure.
The latter receives the original ambient list and one relation more
than that list's length. Postprocessing recovers the exact original
answer, so no change of representatives or subgroup certificates is
needed to use the charge.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H X : Type*} [Group G] [CommGroup H] [DecidableEq H]

def program (s : ℕ) (ps : List (G × H)) (y : H) : Plan G H (Option (List G × G)) :=
  (components s ps (smallPrimes s)).bind fun a =>
  (tpow y a.1).bind fun z =>
  (equal z 1).bind fun hit =>
    if hit then
      (success s a.1 a.2 ps y).bind fun r => .done (some r)
    else .done none

def raw (s : ℕ) (ps : List (G × H)) (y : H) : Option (List G × G) :=
  let t := imageOrder s ps
  let a := imagePair s ps
  if y^t = 1 then
    some (relations ps a.1 t (scalarLift s t a),scalarLift s t a y)
  else none

def units (s g : ℕ) := imageUnits s g + (powUnits s + (1 + successUnits s g))

theorem program_spec (s : ℕ) (ps : List (G × H)) (y : H)
    (hG : ∀ g : G, g^s.factorial = 1) (ht : imageOrder s ps ∣ s.factorial) :
    Computes (program s ps y) (raw s ps y) (units s ps.length) := by
  unfold program units
  refine (image_spec s ps).bind ?_
  refine (target_power y (divisor (Nat.le_of_dvd (Nat.factorial_pos _) ht))).bind ?_
  refine (Computes.equal _ _).bind ?_
  by_cases h : y^imageOrder s ps = 1
  · simp only [raw,h,decide_true,ite_true]
    exact (success_spec hG ht _ _ _).bind (b := 0) (Computes.done _)
  · simp only [raw,h,decide_false,Bool.false_eq_true,ite_false]
    exact (Computes.done _).relax (Nat.zero_le _)

theorem raw_length (s : ℕ) (ps : List (G × H)) (y : H) {z : List G × G}
    (hz : raw s ps y = some z) : z.1.length = ps.length+1 := by
  simp only [raw] at hz
  split at hz
  · cases hz
    exact relations_length _ _ _ _
  · contradiction

variable [Fintype X] (ρ : RightAction G X)

theorem source_bound (hρ : Function.Injective ρ.toPerm) (g : G) :
    g^(Fintype.card X).factorial = 1 := pow_bound ρ hρ (MonoidHom.id G) g

variable [DecidableEq G] [DecidableEq X] (xs : List X) (ps : List (G × H)) (y : H)

def close (out : Option (List G × G)) : Option (GeneratorCoset G) :=
  out.map fun z => ⟨NormalList.compute ρ xs (ps.map Prod.fst) z.1,z.2⟩

theorem close_raw :
    close ρ xs ps (raw (Fintype.card X) ps y) = multiplicative ρ xs ps y := by
  simp only [close,raw,multiplicative]
  split <;> rfl

variable [Finite H] (hρ : Function.Injective ρ.toPerm)
    (χ : G →* H) (hp : ∀ z ∈ ps, χ z.1 = z.2)
include hρ hp

omit [DecidableEq G] [DecidableEq X] in
theorem preimage_spec :
    let s := Fintype.card X
    Computes (program s ps y) (raw s ps y) (units s ps.length) :=
  program_spec _ _ _ (source_bound ρ hρ) (imageOrder_dvd _ ps χ hp (pow_bound ρ hρ χ))

theorem preimage_exact :
    close ρ xs ps ((program (Fintype.card X) ps y).run service) = multiplicative ρ xs ps y := by
  rw [(preimage_spec ρ ps y hρ χ hp).run,close_raw]

theorem preimage_correct [IsCyclic H] (hx : ∀ x, x ∈ xs)
    (hg : listGroup (ps.map Prod.fst) = ⊤) :
    answers (close ρ xs ps ((program (Fintype.card X) ps y).run service)) = {g | χ g = y} := by
  rw [preimage_exact ρ xs ps y hρ χ hp]
  exact multiplicative_correct ρ xs ps y hρ hx χ hp hg

end GI.FiniteAlgebra.ScalarProgram
