module

public import GIMachine.First.Quartic.Projection.Inflation.Plan.Atom

@[expose] public section

/-!
# One pass of the normal section search

An accepted interval is tested against the stable commutator cut.
When no proper cut remains the pass keeps the current generators
unchanged. Every other pass strictly decreases the upper rank and
leaves the eventual selected slice unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Plan

open Formula Image GI.Faithful GI.Faithful.Layer

variable {d : ℕ} {J : TopBase d} {B : Slice J}

abbrev Above (B : Slice J) := {U : Slice J // B.group < U.group}

def refineCut (p : Above B) : Above B :=
  let M := B.cut p.val
  letI := M.leTest B
  letI := p.val.leTest M
  if hl : M.group ≤ B.group then p
  else if p.val.group ≤ M.group then p
  else ⟨M, lt_of_le_not_ge (B.lower p.val) hl⟩

def pass (p : Above B) : Above B :=
  match B.decide p.val p.property with
  | .split M hl _ => ⟨M,hl⟩
  | .accept _ => refineCut p

def selected (p : Above B) := (B.select p.val p.property).node.upper

theorem progress (p : Above B) :
    (pass p = p ∧ selected p = p.val) ∨
    ((pass p).val.rank < p.val.rank ∧ selected p = selected (pass p)) := by
  rw [show selected p = (B.select p.val p.property).node.upper from rfl, Slice.select]
  unfold pass
  cases B.decide p.val p.property with
  | split M hl hu =>
    right
    exact ⟨M.rank_mono p.val hu, rfl⟩
  | accept h =>
    by_cases hl : (B.cut p.val).group ≤ B.group
    · left
      simp only [refineCut, dite_eq_left hl, and_self]
    by_cases hu : p.val.group ≤ (B.cut p.val).group
    · left
      simp only [refineCut, dite_eq_right hl, dite_eq_left hu, ite_eq_left hu, and_self]
    right
    simp only [refineCut, dite_eq_right hl, dite_eq_right hu, ite_eq_right hu]
    exact ⟨(B.cut p.val).rank_mono p.val
      (lt_of_le_not_ge (B.upper p.val p.property.le) hu), rfl⟩

theorem reaches (p : Above B) (n : ℕ) (hn : p.val.rank ≤ n) :
    (pass^[n] p).val = selected p := by
  induction n generalizing p with
  | zero =>
    have := B.rank_mono p.val p.property
    omega
  | succ n ih =>
    rcases progress p with ⟨h,he⟩ | ⟨h,he⟩
    · rw [Function.iterate_fixed h, he]
    · rw [Function.iterate_succ_apply, he]
      exact ih (pass p) (by omega)

def fromAtom (p : Above B) : Slice J :=
  let M := B.grow (B.pick p.val p.property).val.val
  letI := p.val.leTest M
  if p.val.group ≤ M.group then (refineCut p).val else M

def route (p : Above B) : Slice J :=
  let M := B.derived p.val
  letI := M.leTest B
  letI := p.val.leTest M
  if M.group ≤ B.group then fromAtom p
  else if p.val.group ≤ M.group then fromAtom p
  else M

theorem pass_eq (p : Above B) : (pass p).val = route p := by
  by_cases hl : (B.derived p.val).group ≤ B.group
  · by_cases hm : p.val.group ≤ (B.grow (B.pick p.val p.property).val.val).group <;>
      simp only [pass, route, Slice.decide, dite_eq_left hl, ite_eq_left hl, Slice.useAtom, fromAtom,
        hm, ↓reduceDIte, ↓reduceIte]
  by_cases hu : p.val.group ≤ (B.derived p.val).group
  · by_cases hm : p.val.group ≤ (B.grow (B.pick p.val p.property).val.val).group <;>
      simp only [pass, route, Slice.decide, dite_eq_right hl, ite_eq_right hl, dite_eq_left hu, ite_eq_left hu,
        Slice.useAtom, fromAtom, hm, ↓reduceDIte, ↓reduceIte]
  simp only [pass, route, Slice.decide, dite_eq_right hl, ite_eq_right hl, dite_eq_right hu, ite_eq_right hu]

end GI.RAM.First.Quartic.Inflation.Plan
