module

public import GIReduce.LogSquared.Positions.TreeLabels

@[expose] public section

/-!
# Recognizing the corrected kernel on a basis and complement generators
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra Module Discrepancy
namespace Batch
variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    (ρ : ProjectiveRight F H V) {n : ℕ} (b : Basis (Fin n) F V)
    (D K : Subgroup H) (sep : ∀ d ∈ D, ∀ k ∈ K, Commute d k)
    (s : List K)

theorem on_generators (hs : listGroup s = ⊤) (d : H) :
    d ∈ Discrepancy.cut ρ D K sep ↔ d ∈ D ∧ ∀ k ∈ s, Exact ρ d k.val := by
  rw [Discrepancy.cut_iff]
  refine ⟨fun h => ⟨h.1,fun k _ => h.2 k k.property⟩,?_⟩
  rintro ⟨hd,he⟩
  let P := defect ρ D K sep
  let a : D := ⟨d,hd⟩
  have hl : listGroup s ≤ (P.hom a).ker := by
    apply (Subgroup.closure_le _).mpr
    intro k hk
    exact MonoidHom.mem_ker.mpr (P.exact_one a k (fun v => by
      rw [Units.val_one,one_smul]; exact he k hk v))
  rw [hs] at hl
  have hm : a ∈ P.hom.ker :=
    MonoidHom.mem_ker.mpr (MonoidHom.ext fun k =>
      MonoidHom.mem_ker.mp (hl (Subgroup.mem_top k)))
  exact ⟨hd,fun k hk => (P.kernel a).mp hm ⟨k,hk⟩⟩

variable [DecidableEq F]

def same (d k : H) :=
  let _ : DecidableEq V := Function.Injective.decidableEq b.equivFun.injective
  (List.finRange n).all fun i =>
    decide (ρ.act d (ρ.act k (b i)) = ρ.act k (ρ.act d (b i)))

theorem same_iff (d k : H) : same ρ b d k ↔ Exact ρ d k := by
  simp only [same,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  refine ⟨fun h v => ?_,fun h i => h _⟩
  have he : (ρ.act k).trans (ρ.act d) = (ρ.act d).trans (ρ.act k) := b.ext' h
  exact DFunLike.congr_fun he v

def member (s : List K) (test : H → Bool) (d : H) :=
  test d && s.all (fun k => same ρ b d k.val)

theorem member_iff (hs : listGroup s = ⊤) (test : H → Bool)
    (ht : ∀ d, test d ↔ d ∈ D) (d : H) :
    member ρ b K s test d ↔ d ∈ Discrepancy.cut ρ D K sep := by
  simp only [member,Bool.and_eq_true,List.all_eq_true,same_iff,ht,on_generators ρ D K sep s hs]

end Batch

end Mixed
end GI.LogSquared.Positions
end

