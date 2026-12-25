module

public import GIReduce.LogSquared.Tables.Outer

@[expose] public section

/-!
# Forgetting tags with identical constraints

Every tag at a node checks all rows of that node. Fix a single source
tag and take the union over its possible targets. The union already
is the parent entry, so no subset matching on the tags is necessary.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (hg : GammaHat d L) (rels : List G) (hr : listGroup rels = μ.ker)

variable (p : Layer ρ σ) (c : Cells G n)

def Uniform (T : Table G (Fin n)) : Prop :=
  ∀ i j, p.parent i = p.parent j → ∀ g, g ∈ T i (ρ.act i g) → g ∈ T j (ρ.act j g)

def tag (a : Fin m) : Fin n := (p.children a).atRow ⟨0,p.positive a⟩

theorem tag_parent (a : Fin m) : p.parent (tag p a) = a := p.parent_at a _

def pieces (a b : Fin m) := (p.children b).points.map (c (tag p a))

def forget : Cells G m := fun a b => shrink R (GeneratorCoset.merge (pieces p c a b))

theorem forget_size : SmallCells s (forget R p c) := fun _ _ => shrink_compact _ _

theorem pieces_exact (hc : Compatible ρ (entries c)) (hu : Uniform p (entries c)) (a b : Fin m) :
    (⋃ x ∈ pieces p c a b, (GeneratorCoset.interpret x).solutions) = p.table (entries c) a b := by
  ext g
  rw [p.table_iff,Set.mem_iUnion]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hmem,hg⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmem
    have he : ρ.act (tag p a) g = j := hc.moves hg
    have hb := (p.mem_children b j).mp hj
    subst j
    rw [p.respects,tag_parent] at hb
    exact ⟨hb,fun i hi => hu _ _ ((tag_parent p a).trans hi.symm) g hg⟩
  rintro ⟨hb,hg⟩
  refine ⟨c (tag p a) (ρ.act (tag p a) g),Set.mem_iUnion.mpr
    ⟨List.mem_map_of_mem ((p.mem_children b _).mpr ?_),hg _ (tag_parent p a)⟩⟩
  rw [p.respects,tag_parent,hb]

theorem forget_exact (hc : Compatible ρ (entries c)) (hu : Uniform p (entries c)) :
    entries (forget R p c) = p.table (entries c) := by
  funext a b
  rw [entries,forget,shrink_exact]
  have he := pieces_exact p c hc hu a b
  refine (GeneratorCoset.merge_correct _ ?_).trans he
  rw [he]
  exact fun _ _ _ x y z => (p.compatible hc).ternary x y z

end GI.LogSquared.Star
