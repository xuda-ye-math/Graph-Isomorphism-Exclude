module

public import GIReduce.Abelian.Types.Frame
public import GIMachine.Quartic.Affine.LabelStep.Result

@[expose] public section

/-!
# The comparison child as an affine restriction

The child has the stabilizer subgroup itself as its group. The projection
is onto the full isotypic component, even when there is just one label.
No strict decrease in dimension is needed for this representation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra GI.Abelian.Types GI.FiniteAlgebra.Solvable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension) (a : Labels N s)

set_option maxHeartbeats 800000 in
theorem frame_gens : (frame N s hs hn a).gens = generators N s hs hn a := by
  unfold frame
  rfl

def componentRestriction : N.Restriction where
  child := frame N s hs hn a
  embed := (stabilizer a).subtype
  faithful := (stabilizer a).subtype_injective
  compatible _ := rfl
  points := rfl
  short := by
    rw [frame_gens]
    exact (short N s hs hn a).trans (le_max_right _ _)
  narrow := (narrow N s hs hn a).le
  project := a.val.val.rangeRestrict
  onto w := ⟨w.val,Subtype.ext (part_fixed a w.property)⟩
  equivariant := by
    intro g v
    have h : (labelsAction N s).act a g.val = a := g.property
    have hx : N.action.onEnd.act g.val a.val.val = a.val.val :=
      congrArg (fun z : Labels N s => z.val.val) h
    exact Subtype.ext (LinearMap.congr_fun ((N.action.conjugate_fixed _ _).mp hx).symm v)
  kernel := by
    erw [Subgroup.range_subtype]
    intro g hg
    exact Subtype.ext (Subtype.ext (N.trivial_conjugate hg a.val.val))
  simple := frame_simple N s hs hn a
  positive := frame_pos N s hs hn a
  weight := by
    erw [Subgroup.range_subtype]
    have := finite_index N.action (listGroup s)
    have hle : N.action.intertwiners ⊤ ≤ N.action.intertwiners (listGroup s) := by
      intro T hT
      exact (N.action.intertwiners_iff _ _).mpr fun g _ =>
        (N.action.intertwiners_iff _ _).mp hT g (Subgroup.mem_top _)
    exact N.action.weight_part (normalized N.action (listGroup s)) a hs
      (N.commutant_field hs hn) hle rfl (localAction a) (fun _ _ => rfl)

private theorem mapped {G Y : Type} [Group G] (H : Subgroup G) (xs : List G)
    (e : listGroup xs = H) (f : G → Y) :
    (Transport.asMembers H xs e).map (fun g => f g.val) = xs.map f := by
  rw [Transport.asMembers,List.map_map]
  exact List.attach_map_val (l := xs) (f := f)

theorem componentGenerators {Y : Type} (f : N.G → Y) :
    (frame N s hs hn a).gens.map (fun g => f g.val) = (rows N s hs hn a).map f := by
  dsimp only [frame,generators]
  exact mapped (stabilizer a) (rows N s hs hn a) (rows_exact N s hs hn a) f

end GI.Vector.Affine.Frame.Types
