module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Profile

@[expose] public section

/-!
# Bounded search for the two isotropic profiles

Test the r² ordered pairs of residues in lexicographic order. Every
exponent in either output is smaller than the section prime r.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Isotropic

variable (r : ℕ) [Fact r.Prime]

def pairs (r : ℕ) := List.range r ×ˢ List.range r

omit [Fact r.Prime] in
theorem pairs_length : (pairs r).length = r ^ 2 := by
  rw [pairs,List.length_product,List.length_range,sq]

def admissible (z : ℕ × ℕ) : Bool :=
  decide ((z.1 : ZMod r)^2 + (z.2 : ZMod r)^2 = -1)

def residues : ZMod r × ZMod r :=
  let z := ((pairs r).find? (admissible r)).getD (0,0)
  (z.1,z.2)

theorem residues_spec : (residues r).1 ^ 2 + (residues r).2 ^ 2 = -1 := by
  unfold residues
  cases h : (pairs r).find? (admissible r) with
  | none =>
    obtain ⟨x,y,he⟩ := ZMod.sq_add_sq r (-1)
    apply False.elim
    apply List.find?_eq_none.mp h (x.val,y.val)
      (List.mem_product.mpr ⟨List.mem_range.mpr x.val_lt,List.mem_range.mpr y.val_lt⟩)
    simpa only [admissible,decide_eq_true_eq,ZMod.natCast_zmod_val,sq] using he
  | some z =>
    have hz := List.find?_some h
    unfold admissible at hz
    exact of_decide_eq_true hz

def plane : Profile × Profile :=
  let z := residues r
  (⟨1,0,z.1.val,(-z.2).val⟩,⟨0,1,z.2.val,z.1.val⟩)

theorem plane_spec :
    let u := (plane r).1
    let v := (plane r).2
    u.a = 1 ∧ u.b = 0 ∧ v.a = 0 ∧ v.b = 1 ∧
    r ∣ u.dot u ∧ r ∣ v.dot v ∧ r ∣ u.dot v := by
  have h := residues_spec r
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩
  all_goals
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Profile.dot,plane,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,
      ZMod.natCast_zmod_val]
  · linear_combination h
  · linear_combination h
  · ring

theorem exponents :
    ∀ z ∈ [(plane r).1,(plane r).2], z.a < r ∧ z.b < r ∧ z.c < r ∧ z.d < r := by
  have hr := (Fact.out : r.Prime)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact ⟨hr.one_lt,hr.pos,ZMod.val_lt _,ZMod.val_lt _⟩
  · exact ⟨hr.pos,hr.one_lt,ZMod.val_lt _,ZMod.val_lt _⟩

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
