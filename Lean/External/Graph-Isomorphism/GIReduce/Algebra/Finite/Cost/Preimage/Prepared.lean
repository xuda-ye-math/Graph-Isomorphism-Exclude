module

public import GIReduce.Algebra.Finite.Cost.Preimage.Multiplicative

@[expose] public section

/-!
# Powering the input character and the target

The subgroup test for scalar subspace transport raises every image to
the order of the stabilizer. Count these powers before the scalar
dialogue. The exponent need not divide the source factorial, so its
length has a separate parameter.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H X : Type*} [Group G] [CommGroup H] [DecidableEq H]
    (χ : G →* H) (m : ℕ)

def preparePairs : List G → Plan G H (List (G × H))
  | [] => .done []
  | g :: gs =>
    (preparePairs gs).bind fun ps =>
    (tpow (χ g) m).bind fun z => .done ((g,z)::ps)

theorem preparePairs_spec (gs : List G) {w : ℕ} (hm : m < 2^w) :
    Computes (preparePairs χ m gs) (gs.map fun g => (g,χ g ^ m)) (gs.length * (2*w)) := by
  induction gs with
  | nil => exact (Computes.done _).relax (Nat.zero_le _)
  | cons g gs ih =>
    rw [preparePairs,List.map_cons,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    exact (power_bound _ Computes.target _ hm).bind (b := 0) (Computes.done _)

def prepare (s : ℕ) (gs : List G) (y : H) : Plan G H (Option (List G × G)) :=
  (preparePairs χ m gs).bind fun ps =>
  (tpow y m).bind fun z => program s ps z

def prepareUnits (s g w : ℕ) := g*(2*w) + (2*w + units s g)

variable [Fintype X] [Finite H] (ρ : RightAction G X) (hρ : Function.Injective ρ.toPerm)
    (gs : List G) (y : H)
include hρ

theorem prepare_spec {w : ℕ} (hm : m < 2^w) :
    let s := Fintype.card X
    Computes (prepare χ m s gs y) (raw s (gs.map fun g => (g,χ g ^ m)) (y^m))
      (prepareUnits s gs.length w) := by
  let f := (powMonoidHom m).comp χ
  let ps := gs.map fun g => (g,χ g ^ m)
  have hp : ∀ z ∈ ps, f z.1 = z.2 := by
    intro z hz
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
    rfl
  have he := preimage_spec ρ ps (y^m) hρ f hp
  have hl : ps.length = gs.length := List.length_map ..
  rw [hl] at he
  intro s
  unfold prepare prepareUnits
  refine (preparePairs_spec χ m gs hm).bind ?_
  refine (power_bound _ Computes.target _ hm).bind ?_
  exact he

variable [DecidableEq G] [DecidableEq X]

theorem prepare_exact (xs : List X) {w : ℕ} (hm : m < 2^w) :
    close ρ xs (gs.map fun g => (g,χ g ^ m))
      ((prepare χ m (Fintype.card X) gs y).run service) =
      multiplicative ρ xs (gs.map fun g => (g,χ g ^ m)) (y^m) := by
  rw [(prepare_spec χ m ρ hρ gs y hm).run,close_raw]

end GI.FiniteAlgebra.ScalarProgram
