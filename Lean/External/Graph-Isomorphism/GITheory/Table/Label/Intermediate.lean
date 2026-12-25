module

public import GITheory.Table.Label.Domain

@[expose] public section

/-!
# The subgroup for an intermediate restriction

To expose the restriction to B within A, intersect T with the
pointwise stabilizer of B. The low call uses this smaller auxiliary
group on A ∖ B. The high call uses the original auxiliary group on B.
-/

namespace GI.Tables.Label

variable {H : Type} [Group H] {n m : ℕ} {ρ : RightAction H (Fin n)}
    {σ : RightAction H (Fin m)} {A B : Finset (Fin n)} {M K T : Subgroup H}

def middle (ρ : RightAction H (Fin n)) (B : Finset (Fin n)) (M T : Subgroup H) :=
  (T ⊓ ρ.atPoints B) ⊔ M

namespace Domain

variable (h : Domain ρ A M K T)

include h

theorem low (hb : Preserves ρ M B) :
    Domain ρ (A \ B) M (middle ρ B M T) (T ⊓ ρ.atPoints B) := by
  refine ⟨h.stable.sdiff hb, ?_, rfl, ?_⟩
  · apply Subgroup.le_normalizer_iff.mpr
    rintro g hg t ⟨ht,ht'⟩
    exact ⟨Subgroup.le_normalizer_iff.mp h.normalize _ hg _ ht,
      Subgroup.le_normalizer_iff.mp hb.normalizes _ hg _ ht'⟩
  · rintro g ⟨⟨ht,hg⟩,hg'⟩
    refine h.lower ⟨ht,(ρ.mem_atPoints _ _).mpr ?_⟩
    intro x hx
    by_cases he : x ∈ B
    · exact (ρ.mem_atPoints _ _).mp hg _ he
    exact (ρ.mem_atPoints _ _).mp hg' _ (Finset.mem_sdiff.mpr ⟨hx,he⟩)

theorem high (hb : Preserves ρ M B) : Domain ρ B (middle ρ B M T) K T := by
  refine ⟨sup_le (preserves_of_fixed inf_le_right) hb, ?_, ?_, le_sup_left⟩
  · exact sup_le (inf_le_left.trans Subgroup.le_normalizer) h.normalize
  · rw [middle, ← sup_assoc, sup_of_le_left (show T ⊓ ρ.atPoints B ≤ T from inf_le_left), h.upper]

theorem singleton (x : Fin n) (ha : A = {x}) :
    M ≤ ρ.stabilizer x ∧ K ⊓ ρ.stabilizer x ≤ M := by
  subst A
  have hs : ρ.atPoints {x} = ρ.stabilizer x := by
    ext g
    simp only [ρ.mem_atPoints,Finset.mem_singleton,forall_eq,ρ.mem_stabilizer]
  have hm : M ≤ ρ.stabilizer x := by
    intro g hg
    rw [ρ.mem_stabilizer]
    simpa only [Subset.act_singleton,Finset.singleton_inj] using
      (show (Subset.action ρ).act {x} g = {x} from h.stable hg)
  exact ⟨hm, by rw [← hs]; exact h.detect (hs.symm ▸ hm)⟩

def point (h : Domain ρ A M K T) (p : Layer ρ σ) (x : Fin n) (ha : A = {x}) : Point M K :=
  ⟨n,ρ,x,(h.singleton x ha).1,(h.singleton x ha).2,m,σ,p⟩

end Domain

theorem domain_univ (ρ : RightAction H (Fin n)) (h : ρ.toPerm.ker ≤ M) :
    Domain ρ Finset.univ M ⊤ ⊤ := by
  refine ⟨preserves_of_act (fun _ _ _ _ => Finset.mem_univ _),
    Subgroup.le_normalizer_of_normal, by rw [sup_of_le_left (le_top : M ≤ ⊤)], ?_⟩
  intro g hg
  apply h
  rw [MonoidHom.mem_ker,← inv_inj,inv_one]
  apply Equiv.ext
  intro x
  exact (ρ.inv_toPerm_apply _ _).trans ((ρ.mem_atPoints _ _).mp hg.2 _ (Finset.mem_univ _))

end GI.Tables.Label
