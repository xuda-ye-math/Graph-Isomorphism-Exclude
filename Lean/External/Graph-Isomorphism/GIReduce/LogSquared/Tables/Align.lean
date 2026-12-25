module

public import GIReduce.LogSquared.Tables.Meet
public import GITheory.Table.Alignment

@[expose] public section

/-!
# Restricting all entries to an outer coset

Shift the target back before intersecting with the stabilizer.
The same table is read on its subgroup after these intersections.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable (ρ : RightAction G (Fin n)) (σ : RightAction G (Fin m)) (a : Fin m)
    (c : Cells G n) (u : G) (f : Reply I) (hk : μ.ker ≤ σ.stabilizer a)

def keep : Answer G := some ⟨Sift.stabilizerList σ a R.gens,1⟩

theorem keep_eq : (GeneratorCoset.interpret (keep R σ a)).solutions = σ.stabilizer a := by
  change RightSet (listGroup (Sift.stabilizerList σ a R.gens)) 1 = _
  rw [Sift.stabilizerList_correct,R.generated,top_inf_eq]
  ext g
  rw [mem_rightSet,inv_one,mul_one]
  rfl

def slice (i j : Fin n) : Solver I (Answer (σ.stabilizer a)) :=
  (meet R rels hr hg (shift u⁻¹ (c i (ρ.act j u))) (keep R σ a)).bind fun z =>
    .done ((Scope.stabilizer R σ a).read z)

variable (i j : Fin n)

theorem slice_budget (hb : 1 ≤ B) :
    Budget B s 1 f (slice R hg rels hr ρ σ a c u i j) := by
  rw [Budget,slice,Query.requests_bind,Query.requests,List.append_nil]
  exact meet_budget R rels hr hg _ _ f hb

theorem slice_size :
    Compact s ((slice R hg rels hr ρ σ a c u i j).run f) := by
  rw [slice,Query.run_bind,Query.run]
  exact (Scope.stabilizer R σ a).read_compact (meet_size R rels hr hg _ _ f)

include hk in
theorem slice_exact (hv : Row.Rows μ.ker c)
    (h : Valid f (slice R hg rels hr ρ σ a c u i j)) :
    Exact ((slice R hg rels hr ρ σ a c u i j).run f)
      (alignTable ρ (entries c) (σ.stabilizer a) u i j) := by
  have hkeep : Stable μ.ker (GeneratorCoset.interpret (keep R σ a)).solutions := by
    rw [keep_eq]
    exact fun _ _ hx hy => (σ.stabilizer a).mul_mem (hk hy) hx
  rw [slice,valid_bind] at h
  have he := meet_exact R rels hr hg _ _ f (stable_shift u⁻¹ (hv i (ρ.act j u))) hkeep h.1
  rw [Exact,keep_eq] at he
  rw [slice,Query.run_bind,Query.run]
  apply (Scope.stabilizer R σ a).read_image
  rw [Exact,he]
  ext g
  rw [Set.mem_inter_iff,shift_iff,inv_inv]
  exact ⟨fun h => ⟨⟨g,h.2⟩,h.1,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨hx,x.property⟩⟩

end GI.LogSquared.Star
