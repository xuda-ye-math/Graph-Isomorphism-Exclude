module

public import GIMachine.Quartic.Aligned.Joined.Diagonal
public import GIReduce.Bound.Height.Normalize.Project

@[expose] public section

/-!
# Pulling back through an injective diagonal

A chosen lift is unique on the specified image. Every appended kernel
generator is the identity, so right-to-left canonical compression
removes the entire extra list. We recover the exact numbered output,
including the order of its generators, by projecting just one column.
-/

namespace GI.RAM.QuarticJoined

open GI.Faithful GI.Faithful.Ordinary.Matching.Problem

variable {G H : Type} [Group G] [Group H] {d n : ℕ}
    (M : Numbered d n G) {f : G →* H} {A : Subgroup G}
    (r : Lifts f A) (hf : Function.Injective f) (ρ : H →* Perm n)
    (agree : ∀ g, ρ (f g) = M.action g)

include hf in
theorem trivial_tail (l : List G) :
    Tables.Fibers.compress M (l ++ r.kernel) = Tables.Fibers.compress M l := by
  apply Window.compress_tail (Tables.Fibers.member_spec M)
  intro g hg
  have h : g ∈ listGroup r.kernel := Subgroup.subset_closure hg
  rw [r.kernel_eq] at h
  exact hf ((MonoidHom.mem_ker.mp h.2).trans (map_one f).symm)

noncomputable def slice (u : H) (z : GeneratorCoset H) : GeneratorCoset (Perm n) :=
  ⟨compressGenerators (z.generators.map ρ),ρ z.rep * (ρ u)⁻¹⟩

include hf agree in
theorem peel (u : H) (z : GeneratorCoset H)
    (hz : z.solutions ⊆ RightSet (A.map f) u) :
    (Tables.shrink M (r.pullAnswer 1 (translate u⁻¹ (some z)))).map
      (GeneratorCoset.project M.action) = some (slice ρ u z) := by
  have hr := hz (show z.rep ∈ z.solutions from mem_rightSet_self _ _)
  have hg : listGroup z.generators ≤ A.map f := by
    rw [rightSet_eq_of_mem hr] at hz
    exact fun g hg => (mul_mem_rightSet g _ _).mp (hz ((mul_mem_rightSet g _ _).mpr hg))
  have e : (z.generators.map r.pick).map M.action = z.generators.map ρ := by
    rw [List.map_map]
    apply List.map_congr_left
    intro g h
    exact (agree _).symm.trans (congrArg ρ (r.maps g (hg (Subgroup.subset_closure h))))
  have he : M.action (r.representative 1 (z.rep*u⁻¹)) = ρ z.rep * (ρ u)⁻¹ := by
    rw [← agree, r.representative_maps, map_mul, map_inv]
    rw [map_one,mem_rightSet,inv_one,mul_one]
    exact hr
  change some (GeneratorCoset.mk
    ((Tables.Fibers.compress M (z.generators.map r.pick ++ r.kernel)).map M.action)
    (M.action (r.representative 1 (z.rep*u⁻¹)))) = _
  rw [trivial_tail M r hf,Tables.Fibers.compress_map,e,he]
  rfl

end GI.RAM.QuarticJoined
