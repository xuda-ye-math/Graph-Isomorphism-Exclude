module

public import GITheory.Table.LayerWreath
public import GIReduce.Table.One.PairCost

@[expose] public section

/-!
# One short request between two blocks

The children are indexed in the source order and its transported image.
All generators live in the original ambient group. A matching assignment
gives the independent coset. A Schreier list gives the diagonal copy of
the source stabilizer, with the chosen transporter as representative.
-/

namespace GI.Tables.Layer

open GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G)

abbrev grid : Grid G where
  rows := (p.children a).points.length
  cell i j := c ((p.children a).atRow i) (ρ.act ((p.children a).atRow j) u)

theorem grid_entries :
    entries (p.grid a c u).cell = p.aligned a (entries c) u := rfl

def stabilizerList (R : Numbered d s G) (σ : RightAction G (Fin m)) (a : Fin m) :
    List (σ.stabilizer a) :=
  inside _ (Sift.stabilizerList σ a R.gens) (by
    rw [Sift.stabilizerList_correct, R.generated, top_inf_eq])

theorem stabilizerList_exact :
    listGroup (stabilizerList R σ a) = ⊤ := inside_generates _ _ _

theorem stabilizerList_length :
    (stabilizerList R σ a).length ≤ m * (2 * R.gens.length) := by
  simpa only [stabilizerList, inside, List.length_map, List.length_attach, Fintype.card_fin]
    using Sift.stabilizerList_length σ a R.gens

def right : GeneratorCoset (p.Local a) :=
  ⟨(stabilizerList R σ a).map (p.copy a), p.translate a u⟩

theorem right_exact : (p.right R a u).solutions = p.track a u := by
  rw [GeneratorCoset.solutions, right, listGroup_map, stabilizerList_exact, Subgroup.map_top]
  exact Set.ext (p.track_iff a u)

variable (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment)

def request : WreathRequest d G :=
  ⟨(p.children a).points.length, p.positive a, hd, z.coset, p.right R a u⟩

def read (b : (p.request R a c u hd z).overBase.Reply) : Answer G :=
  let w := p.request R a c u hd z
  shrink R ((w.projectAnswer b).map (Shared.project ⟨0, p.positive a⟩))

theorem left_exact (hc : Rectangle (entries c)) :
    z.coset.solutions = p.localSet a (entries c) u :=
  Set.ext (z.coset_iff (p.rectangle a hc u))

theorem read_exact (hc : Rectangle (entries c))
    (b : (p.request R a c u hd z).overBase.Reply)
    (h : (p.request R a c u hd z).overBase.Good s b) :
    Exact (p.read R a c u hd z b) (p.table (entries c) a (σ.act a u)) := by
  let w := p.request R a c u hd z
  let i : (p.children a).Index := ⟨0, p.positive a⟩
  have he : (GeneratorCoset.interpret (w.projectAnswer b)).solutions =
      z.coset.solutions ∩ (p.right R a u).solutions := (w.project_good _ h).1
  rw [p.left_exact a c u z hc, p.right_exact] at he
  have hs : (GeneratorCoset.interpret (w.projectAnswer b)).solutions ⊆
      (shared G (p.children a).Index : Set (p.Local a)) :=
    Set.Subset.trans (le_of_eq he) (Set.Subset.trans Set.inter_subset_right (p.track_shared a u))
  exact (shrink_exact R _).trans ((Shared.answer_exact i _ hs).trans
    ((congrArg (Set.image (Shared.read i)) he).trans (p.block_image a _ u i)))

theorem matching_failure (hc : Rectangle (entries c))
    (h : (p.grid a c u).find = none) :
    p.table (entries c) a (σ.act a u) = ∅ := by
  rw [← p.block_image a _ u ⟨0, p.positive a⟩]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
  exact (p.grid a c u).failure (p.rectangle a hc u) h w.outer⁻¹ (fun i => ⟨_, hw i⟩)

end GI.Tables.Layer
