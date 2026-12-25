module

public import GITheory.Bound.Intersection.Inputs
public import GITheory.Table.Closure
public import GIModel.LogSquared

@[expose] public section

/-!
# Complete answers on the original cover for explicit transport
-/

namespace GI.LogSquared.Explicit

variable {v : ℕ} {c : Cover (Fin v)}

abbrev Reply (c : Cover (Fin v)) := Option (GeneratorCoset c.group)

/-- No information about the denominator may be lost by projecting the answer. -/
def Complete (c : Cover (Fin v)) (S : Set c.denote) (r : Reply c) : Prop :=
  (GeneratorCoset.interpret r).solutions = c.project ⁻¹' S ∧
    ∀ a, r = some a → a.generators.length ≤ (v + 1)^2

variable {S : Set c.denote} {r : Reply c}

theorem Complete.project (h : Complete c S r) :
    (GeneratorCoset.interpret (r.map (GeneratorCoset.project c.project))).solutions = S := by
  have he : c.project '' (GeneratorCoset.interpret r).solutions = S := by
    rw [h.1,Set.image_preimage_eq _ c.project_surjective]
  cases r with
  | none => exact (Set.image_empty _).symm.trans he
  | some a => exact (GeneratorCoset.project_correct _ a).trans he

theorem Complete.empty (h : Complete c S r) : r = none ↔ S = ∅ := by
  rw [← h.project]
  cases r with
  | none => exact iff_of_true rfl rfl
  | some a =>
    exact iff_of_false (by simp) (fun he => Set.notMem_empty (c.project a.rep)
      (he ▸ mem_rightSet_self _ _))

/-- Recover the preimage of the entire source subgroup from any solution. -/
theorem Complete.success {a : GeneratorCoset c.group} (h : Complete c S (some a)) :
    c.project a.rep ∈ S ∧
    (∀ x : c.group, x ∈ listGroup a.generators ↔ c.project x * c.project a.rep ∈ S) ∧
    c.denominator ≤ listGroup a.generators ∧ a.generators.length ≤ (v+1)^2 := by
  have he : RightSet (listGroup a.generators) a.rep = c.project ⁻¹' S := h.1
  have hw : c.project a.rep ∈ S :=
    show a.rep ∈ c.project ⁻¹' S from he ▸ mem_rightSet_self _ _
  have hm (x : c.group) : x ∈ listGroup a.generators ↔ c.project x * c.project a.rep ∈ S := by
    rw [← map_mul,← Set.mem_preimage,← he,mul_mem_rightSet]
  refine ⟨hw,hm,?_,h.2 a rfl⟩
  intro g hg
  have hk : c.project g = 1 := MonoidHom.mem_ker.mp (by rwa [c.ker_project])
  rw [hm,hk,one_mul]
  exact hw

theorem Complete.coset {a : GeneratorCoset c.group} (h : Complete c S (some a))
    {K : Subgroup c.denote} (he : S = RightSet K (c.project a.rep)) :
    listGroup a.generators = K.comap c.project := by
  ext x
  rw [h.success.2.1,he,mul_mem_rightSet]
  rfl

theorem intersection {t : ℕ} (q : Faithful.Internal t) (a : q.Reply) (h : q.Good a) :
    Complete q.cover q.quotientTarget a :=
  ⟨h.1.trans q.target_lifts,fun b he => (h.2 b he).trans
    (Nat.pow_le_pow_left (Nat.le_succ _) _)⟩

end GI.LogSquared.Explicit

