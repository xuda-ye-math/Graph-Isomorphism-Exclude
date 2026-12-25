module

public import GIReduce.Bound.Ordinary.Matching.Orbits

@[expose] public section

/-!
# Returning a quotient answer inside the original coset

First restore the representative absorbed into the target, then
pull back through the original projection. The kernel is included
even when the projected answer is a singleton.
-/

namespace GI.Faithful.Ordinary.Matching.Problem

open GI.Tables

variable {G : Type} [Group G] {d m s n : ℕ} (x : Problem d m s n G)

def truncate (a : Answer x.Q) : Answer x.Q :=
  a.map fun z => ⟨z.generators.take (s^2),z.rep⟩

theorem truncate_exact (a : Answer x.Q) (ha : x.table.Good s a) : x.truncate a = a := by
  cases a with
  | none => rfl
  | some z => simp only [truncate,Option.map_some,List.take_of_length_le (ha.2 z rfl)]

def translate (u : G) (a : Answer G) : Answer G :=
  a.map fun z => ⟨z.generators,z.rep * u⟩

theorem mem_translate (u : G) (a : Answer G) (y : G) :
    y ∈ (GeneratorCoset.interpret (translate u a)).solutions ↔
    y * u⁻¹ ∈ (GeneratorCoset.interpret a).solutions := by
  cases a with
  | none => exact Iff.rfl
  | some z =>
    change y * (z.rep * u)⁻¹ ∈ listGroup z.generators ↔ y * u⁻¹ * z.rep⁻¹ ∈ listGroup z.generators
    rw [mul_inv_rev,mul_assoc]

def expand (a : Answer x.Q) : Answer (Perm s) :=
  translate (x.top x.coset.rep) (a.map (GeneratorCoset.project x.Q.subtype))

theorem mem_expand (a : Answer x.Q) (y : Perm s) :
    y ∈ (GeneratorCoset.interpret (x.expand a)).solutions ↔
    y * (x.top x.coset.rep)⁻¹ ∈ x.Q.subtype '' (GeneratorCoset.interpret a).solutions := by
  rw [expand,mem_translate,projected_solutions]

theorem subset_image (a : Answer x.Q) :
    (GeneratorCoset.interpret (x.expand a)).solutions ⊆ x.top '' x.coset.solutions := by
  intro y hy
  rw [GeneratorCoset.solutions,project_coset,mem_rightSet]
  obtain ⟨z,_,he⟩ := (x.mem_expand a y).mp hy
  exact he ▸ z.property

def pull (a : Answer x.Q) := x.lift.pullAnswer x.coset.rep (x.expand (x.truncate a))

theorem pull_exact (a : Answer x.Q) (ha : x.table.Good s a) (g : G) :
    g ∈ (GeneratorCoset.interpret (x.pull a)).solutions ↔
    ∃ h : x.L, h.val * x.coset.rep = g ∧ x.projection h ∈ x.table.solutions := by
  rw [pull,x.truncate_exact a ha,Lifts.pullAnswer_exact _ _ _ (x.subset_image a),
    Set.mem_inter_iff,Set.mem_preimage,x.mem_expand,ha.1]
  constructor
  · rintro ⟨hg,z,hz,he⟩
    let h : x.L := ⟨g * x.coset.rep⁻¹,hg⟩
    have hh : x.projection h = z := by
      apply Subtype.ext
      change x.top (g * x.coset.rep⁻¹) = x.Q.subtype z
      rw [map_mul,map_inv,he]
    exact ⟨h,inv_mul_cancel_right g _,hh.symm ▸ hz⟩
  · rintro ⟨h,rfl,hh⟩
    refine ⟨(mul_mem_rightSet _ _ _).mpr h.property,x.projection h,hh,?_⟩
    rw [map_mul,mul_inv_cancel_right]
    rfl

theorem contains (a : Answer x.Q) (ha : x.table.Good s a) (g : G)
    (hg : g ∈ x.coset.solutions) (hm : x.MatchesAt g) :
    g ∈ (GeneratorCoset.interpret (x.pull a)).solutions := by
  let h : x.L := ⟨g * x.coset.rep⁻¹,hg⟩
  have he : h.val * x.coset.rep = g := inv_mul_cancel_right _ _
  exact (x.pull_exact a ha g).mpr ⟨h,he,x.sound_filter h (he.symm ▸ hm)⟩

theorem complete (a : Answer x.Q) (ha : x.table.Good s a) (hu : x.Uniform) (g : G) :
    g ∈ (GeneratorCoset.interpret (x.pull a)).solutions ↔
    g ∈ x.coset.solutions ∧ x.MatchesAt g := by
  refine ⟨fun hg => ?_,fun h => x.contains a ha g h.1 h.2⟩
  obtain ⟨h,rfl,hh⟩ := (x.pull_exact a ha g).mp hg
  exact ⟨(mul_mem_rightSet _ _ _).mpr h.property,(x.uniform_match hu h).mp hh⟩

end GI.Faithful.Ordinary.Matching.Problem
