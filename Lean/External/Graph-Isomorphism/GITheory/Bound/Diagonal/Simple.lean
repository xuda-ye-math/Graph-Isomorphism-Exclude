module

public import GITheory.Bound.Diagonal.Criterion
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# Automatic independence for nonabelian simple row images

Trivial row actions are allowed. For a nontrivial row its kernel
is minimal among the listed kernels, because an inclusion would
induce a nontrivial quotient of the smaller kernel's simple image.
The perfect layer can then be taken to be the full image.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X : Type*} [Group G] [Group Q] (S : System G Q I X)

def SimpleRows : Prop := ∀ i, Subsingleton (S.Factor i) ∨
  IsSimpleGroup (S.Factor i) ∧ Group.IsPerfect (S.Factor i)

theorem simple_minimal (h : S.SimpleRows) (i : I) [Nontrivial (S.Factor i)] (j : I)
    (hk : S.rowKernel j ≤ S.rowKernel i) : S.rowKernel j = S.rowKernel i := by
  rw [← S.null_le,← S.coordinate_ker j,← S.coordinate_ker i] at hk
  rw [← S.null_eq,← S.coordinate_ker j,← S.coordinate_ker i]
  rcases h j with h' | ⟨h',_⟩
  · have hg (g : S.top.ker) : S.coordinate i g = 1 :=
      hk (show g ∈ (S.coordinate j).ker from Subsingleton.elim _ _)
    obtain ⟨v,hv⟩ := exists_ne (1 : S.Factor i)
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ v
    exact (hv (hg g)).elim
  exact (Simple.kernel_le_iff_eq _ (QuotientGroup.mk'_surjective _) _
    (QuotientGroup.mk'_surjective _)).mp hk

theorem simple_full [Finite I] (h : S.SimpleRows) : S.FullClasses := by
  intro i
  rcases h i with h' | ⟨hi,hp⟩
  · exact top_unique (fun x _ => by
      rw [Subsingleton.elim x 1]
      exact Subgroup.one_mem _)
  apply top_unique
  exact S.supported_layer i ⊤
    (fun A hn hne => (hn.eq_bot_or_eq_top.resolve_left hne).ge) (S.simple_minimal h i)

end GI.Faithful.Linked.System
