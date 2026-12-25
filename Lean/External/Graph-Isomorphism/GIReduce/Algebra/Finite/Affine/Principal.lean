module

public import GIReduce.Algebra.Finite.Affine.Add
public import GIReduce.Algebra.Finite.Scalar.Service

@[expose] public section

/-!
# The affine base when all commutators act trivially

In a nontrivial scalar representation, evaluating the unknown operator
at one nonzero vector is a bijective linear system. Pull back the unique
answer through the multiplicative character. A representation with
trivial linear part uses an additive preimage directly.
-/

namespace GI.FiniteAlgebra.LinearRight

open Transport
open scoped IsMulCommutative

variable {G P V : Type*} [Group G] [DecidableEq G] {p : ℕ} [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [Fintype P] [DecidableEq P]
    (ρ : LinearRight (ZMod p) G V) [ρ.Scalar] (π : RightAction G P)
    (xs : List P) (s : List G) (hs : listGroup s = ⊤)
    (a : Coordinates (ZMod p) V) (d : Coordinates (ZMod p) ρ.operators)
    [DecidableEq ρ.operators] [DecidableEq V]
    (hπ : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs)

def pullVector (t w : V) : Option (GeneratorCoset G) :=
  if t = 0 then
    if w = 0 then some ⟨s,1⟩ else none
  else
    let b := (d.solve a (ρ.evaluate t) w).getD 0
    if hb : b = 0 then none else ρ.pullPower π xs s (ρ.makeUnit d b hb) 1

include hπ hx hs in
theorem pullVector_exact (t w : V) : answers (ρ.pullVector π xs s a d t w) =
    {g | ρ.act g t = w} := by
  rw [pullVector]
  split
  next ht =>
    subst t
    split
    next hw =>
      subst w
      ext g
      change g * (1 : G)⁻¹ ∈ listGroup s ↔ ρ.act g 0 = 0
      rw [hs,map_zero]
      exact iff_of_true (Subgroup.mem_top _) rfl
    next hw =>
      ext g
      exact iff_of_false (fun h => h) (fun he => hw (Eq.symm he |>.trans (map_zero _)))
  next ht =>
    let b := (d.solve a (ρ.evaluate t) w).getD 0
    have he : ρ.evaluate t b = w :=
      d.solve_getD _ _ _ ((ρ.evaluate_bijective ht).2 w)
    have eq (g : G) : ρ.act g t = w ↔ (ρ.character g).val = b :=
      by rw [← he]; exact ⟨fun h => (ρ.evaluate_bijective ht).1 h, fun h => congrArg (ρ.evaluate t) h⟩
    dsimp only
    split
    next hb =>
      ext g
      exact iff_of_false (fun h => h)
        (fun h => (ρ.character g).ne_zero (((eq g).mp h).trans hb))
    next hb =>
      rw [ρ.pullPower_exact π xs s hs hπ hx]
      ext g
      change ρ.character g ^ 1 = ρ.makeUnit d b hb ^ 1 ↔ _
      rw [pow_one,pow_one]
      exact Units.ext_iff.trans (eq g).symm

variable (f : G → V) (hf : ρ.Cocycle f)

def principal (v : V) : Option (GeneratorCoset G) :=
  match s.find? (fun g => decide (ρ.character g ≠ 1)) with
  | none => additiveFiber a π xs s f v
  | some g => ρ.pullVector π xs s a d (f g) ((ρ.act g - 1) v + f g)

include hπ hx hs hf in
theorem principal_exact (hz : ∀ n ∈ commutator G, f n = 0) (v : V) :
    answers (ρ.principal π xs s a d f v) = {g | f g = v} := by
  unfold principal
  split
  next hn =>
    have hker : (⊤ : Subgroup G) ≤ ρ.character.ker := by
      rw [← hs]
      apply (Subgroup.closure_le _).mpr
      intro g hg
      exact of_not_not fun hc => List.find?_eq_none.mp hn g hg (decide_eq_true hc)
    apply additiveFiber_exact _ _ _ _ _ _ hπ hx hs
    intro g h
    have he : ρ.character h = 1 := hker (Subgroup.mem_top _)
    have ht : ρ.act h = 1 := congrArg (fun z : ρ.operatorsˣ => z.val.val) he
    rw [hf,ht]
    rfl
  next g hg =>
    have hh := of_decide_eq_true (List.find?_some
      (p := fun z => decide (ρ.character z ≠ 1)) hg)
    have hn : ρ.act g ≠ 1 := fun he => hh (Units.ext (Subtype.ext he))
    rw [ρ.pullVector_exact π xs s hs a d hπ hx]
    ext x
    exact (ρ.principal_iff f hf hz g hn x v).symm

end GI.FiniteAlgebra.LinearRight
