module

public import GIReduce.LogSquared.Tables.Enter

@[expose] public section

/-!
# A complete level of permuted factors

Incidences map down to stored nodes and up to tags. The first projection
copies old answers. The second computes all tag arrows by a single
transitive image per source. Finally forget the tags by local unions.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {E W l v : ℕ} {α : RightAction G (Fin l)} {β : RightAction G (Fin v)}
    (q : Layer ρ α) (p : Layer ρ σ) (r : Layer σ β)
    (hf : μ.ker ≤ ρ.toPerm.ker) (S : ∀ a, Site (p.children a).action B E W)
    (c : Cells G l) (f : Reply I)

def arrows : Solver I (Cells G m) :=
  matrix (fun a => arrow R hg rels hr p a hf (leaves q c) (S a))

def fan : Solver I (Cells G v) :=
  (arrows R hg rels hr q p hf S c).bind fun y => .done (forget R r y)

theorem fan_size : SmallCells s ((fan R hg rels hr q p r hf S c).run f) := by
  rw [fan,Query.run_bind,Query.run]
  exact forget_size _ _ _

theorem fan_budget (hb : 1 ≤ B) :
    Budget B s (m^2 * expense n E W) f (fan R hg rels hr q p r hf S c) := by
  rw [Budget,fan,Query.requests_bind,Query.requests,List.append_nil,arrows,matrix_requests]
  constructor
  · refine (Query.flatMap_length_le _ _ (expense n E W) ?_).trans
      (by rw [GI.Tables.Layer.pairs_length])
    exact fun ij _ => (arrow_budget R hg rels hr p ij.1 hf (leaves q c) f (S ij.1) ij.2 hb).1
  intro z hz
  obtain ⟨ij,_,hz⟩ := List.mem_flatMap.mp hz
  exact (arrow_budget R hg rels hr p ij.1 hf (leaves q c) f (S ij.1) ij.2 hb).2 _ hz

def levelTable := r.table (p.table (entries (leaves q c)))

theorem fan_matches : Matches β (levelTable q p r c) = Matches α (entries c) := by
  rw [levelTable,r.solutions,p.solutions,leaves_exact]

variable {X : Type} (test : X → G → Prop) (D : Fin l → Set X) (A : Fin v → Set X)
    (cov : FiberCover (D ∘ q.parent) (A ∘ r.parent) p)

include cov in
theorem fan_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (ht : Checks test D α (entries c)) (h : Valid f (fan R hg rels hr q p r hf S c)) :
    entries ((fan R hg rels hr q p r hf S c).run f) = levelTable q p r c := by
  rw [fan,valid_bind] at h
  have he : entries ((arrows R hg rels hr q p hf S c).run f) = p.table (entries (leaves q c)) :=
    matrix_exact _ f _ (fun a b => arrow_exact R hg rels hr p a hf (leaves q c) f (S a) b
      (leaves_rectangle q c hc) (fun i j => hv (q.parent i) (q.parent j))) h.1
  have htag := Checks.parent _ _ _ _ (Checks.copy test D q c ht) cov
  rw [fan,Query.run_bind,Query.run,forget_exact,he]
  · rfl
  · rw [he]
    exact table_compatible p (leaves_rectangle q c hc)
  rw [he]
  exact Checks.uniform _ _ _ htag

include cov in
theorem fan_checks (ht : Checks test D α (entries c)) :
    Checks test A β (levelTable q p r c) :=
  Checks.forget _ _ _ (Checks.parent _ _ _ _ (Checks.copy test D q c ht) cov)

include hf in
theorem fan_stable (hv : Row.Rows μ.ker c) :
    ∀ i j, Stable μ.ker (levelTable q p r c i j) := by
  have hx : Row.Rows μ.ker (leaves q c) := fun i j => hv (q.parent i) (q.parent j)
  intro i j g z hg hz
  have htag := (σ.ker_iff_fixed z).mp (Row.parent_fixed p hf hz)
  have hnode := (β.ker_iff_fixed z).mp (Row.parent_fixed r (Row.parent_fixed p hf) hz)
  rw [levelTable,r.table_iff] at hg ⊢
  refine ⟨by rw [β.act_mul,hnode,hg.1],fun x h => ?_⟩
  rw [σ.act_mul,htag]
  exact hx.layer p hf _ _ (hg.2 x h) hz

end GI.LogSquared.Star
