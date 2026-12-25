module

public import GITheory.Abelian.Types.RowsMatch
public import GITheory.Abelian.Types.Completion

@[expose] public section

/-!
# Recovery of a synchronized solution coset

The construction requires only successful representatives over the top
and a list generating the trivial-top part of the source subgroup.
A permutation chart may identify lifts if it preserves success.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

theorem completion (t : GeneratorCoset Q) (lift : Q → S.group) (k : List S.group)
    (ht : t.solutions = Matches S.action S.projected)
    (hl : ∀ q ∈ t.solutions, S.outer (lift q) = q ∧ lift q ∈ S.solutions)
    (hk : ∀ h : lift t.rep ∈ S.solutions, listGroup k = S.source h ⊓ S.outer.ker) :
    (complete t lift k).solutions = S.solutions := by
  obtain ⟨hr,he⟩ := hl t.rep (mem_rightSet_self _ _)
  have ht' : listGroup t.generators = (S.source he).map S.outer := by
    rw [← S.image,← S.source_coset he,GeneratorCoset.solutions,project_coset] at ht
    exact ((rightSet_eq_iff _ _ _ _).mp ht).1
  let L : GI.Faithful.Lifts S.outer (S.source he) := {
    pick q := lift (q*t.rep) * (lift t.rep)⁻¹
    inside q hq := by
      have hv := hl (q*t.rep) ((mul_mem_rightSet _ _ _).mpr (ht'.ge hq))
      change lift (q*t.rep) * (lift t.rep)⁻¹ * lift t.rep ∈ S.solutions
      rw [inv_mul_cancel_right]
      exact hv.2
    maps q hq := by
      have hv := hl (q*t.rep) ((mul_mem_rightSet _ _ _).mpr (ht'.ge hq))
      rw [map_mul,map_inv,hv.1,hr,mul_inv_cancel_right]
    kernel := k
    kernel_eq := hk he }
  have h := L.generated t.generators ht'.le
  rw [ht',inf_eq_left.mpr (Subgroup.le_comap_map _ _)] at h
  rw [← S.source_coset he,← h]
  rfl

variable {B : Type*} [Group B] (φ : S.group →* B)

theorem through (hφ : ∀ w (hw : w ∈ S.solutions), φ.ker ≤ S.source hw) :
    (φ.comp S.together) ⁻¹' (φ '' S.solutions) = Matches (S.action.comap p.π) S.table := by
  rw [← S.preimage]
  ext g
  constructor
  · rintro ⟨z,hz,he⟩
    have h : S.together g * z⁻¹ ∈ φ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
      exact he.symm
    exact (S.source_coset hz).le (hφ _ hz h)
  · intro hg
    exact ⟨S.together g,hg,rfl⟩

theorem intersection (hφ : ∀ w (hw : w ∈ S.solutions), φ.ker ≤ S.source hw) :
    (↑(φ.comp S.together).range : Set B) ∩ φ '' S.solutions =
      (φ.comp S.together) '' Matches (S.action.comap p.π) S.table := by
  rw [← S.through φ hφ]
  ext z
  constructor
  · rintro ⟨⟨g,rfl⟩,hg⟩
    exact ⟨g,hg,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,rfl⟩,hg⟩

end GI.Abelian.Types.Projection.Rows
