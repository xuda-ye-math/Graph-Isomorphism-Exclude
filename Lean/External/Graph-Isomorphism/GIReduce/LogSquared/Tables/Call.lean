module

public import GIReduce.LogSquared.Tables.Packet
public import GIReduce.LogSquared.Tables.Decode

@[expose] public section

/-!
# A single projected request for a matched pair

Containment in the prescribed group follows just from the outer
permutations. It does not depend on compatibility of the cells or
correctness of any preceding reply.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells G n) (u : G) (l : List (σ.stabilizer a))
    (hl : Image.Covers (p.children a).action l)
    {d : ℕ} (hg : GammaHat d L) (hf : μ.ker ≤ ρ.toPerm.ker)
    (rels : List G) (hr : listGroup rels = μ.ker)
    (z : (p.grid a c u).Assignment) (hz : z ∈ allowed (p.grid a c u) (tops p a l))

include hl hz in
theorem left_inside : Inside (p.children a).action.toPerm.range (left z (tops p a l)) := by
  have h := covers p a c u l hl
  have hx := (h _).mp (allowed_outer _ hz)
  refine ⟨(Subgroup.closure_le _).mpr ?_,hx⟩
  intro w hw
  rcases List.mem_append.mp (show w ∈ gens z (tops p a l) from hw) with hs | ht
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hs
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact (p.children a).action.toPerm.range.one_mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  exact (p.children a).action.toPerm.range.mul_mem ((h _).mp (allowed_outer _ hy)) (Subgroup.inv_mem _ hx)

theorem right_inside : Inside (p.children a).action.toPerm.range (p.right R a u) := by
  refine ⟨?_,(p.children a).action.toPerm.range.one_mem⟩
  rw [Layer.right,listGroup_map,Layer.stabilizerList_exact,Subgroup.map_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨g,rfl⟩

def job : Internal d :=
  ask _ R (tops p a l) (covers p a c u l hl) μ rels hr hg (Row.child_class p a hg hf)
    _ _ (left_inside p a c u l hl z hz) (right_inside R p a u)

def answer (b : (job R p a c u l hl hg hf rels hr z hz).Reply) : Answer G :=
  decode R p a (read _ R (tops p a l) (covers p a c u l hl) μ rels hr hg
    (Row.child_class p a hg hf) _ _ (left_inside p a c u l hl z hz) (right_inside R p a u) b)

theorem answer_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (b : (job R p a c u l hl hg hf rels hr z hz).Reply)
    (hb : (job R p a c u l hl hg hf rels hr z hz).Good b) :
    Exact (answer R p a c u l hl hg hf rels hr z hz b) (p.table (entries c) a (σ.act a u)) :=
  decode_exact R p a c u l hl z hz hc hf hv _
    (read_exact _ R _ (covers p a c u l hl) μ rels hr hg (Row.child_class p a hg hf)
      _ _ (left_inside p a c u l hl z hz) (right_inside R p a u) b hb)

end GI.LogSquared.Star
