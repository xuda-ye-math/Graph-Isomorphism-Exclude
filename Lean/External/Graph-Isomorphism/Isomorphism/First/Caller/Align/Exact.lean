module

public import Isomorphism.First.Caller.Align.Packet
public import GIMachine.First.Align.Matrix
public import GIMachine.First.Align.Word

@[expose] public section

/-!
# The exact aligned input before matching

The faithful and lower searches give the two images of the very same
transporter and stabilizer list. Their outputs reconstruct the source
stabilizer on the numbered children and the entire transported grid.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Align

open GI.RAM GI.Tables GI.RAM.First.Align
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m) (c : Cells G n)

theorem ambient_wire :
    ambient (packet R ρ c) = (Codec.permutation s).list.put (R.gens.map R.action) := by
  rw [ambient_eq]
  change (Codec.permutation s).list.put ((columns R ρ).map Prod.fst) = _
  rw [columns,List.map_map]
  rfl

theorem result_wire (u : G) :
    let l := Layer.stabilizerList R σ a
    result (packet R ρ c) (sourceRows p a)
      (coset (values σ a R.action l) (R.action u))
      (coset (values σ a ρ.toPerm l) (ρ.toPerm u)) = alignedRaw R p a c u := by
  intro l
  rw [result,ambient_wire,source_length]
  change Codec.nat.put s ++ (Codec.nat.put (p.children a).points.length ++
    (shift s _ ++ (_ ++ (stabilizers s n _ _ _ ++ _)))) = _
  rw [shift_eq,stabilizers_eq]
  unfold packet
  rw [grid_eq]
  rfl

theorem output_wire : (bundle R p a b c).output = alignOutput R p a b c := by
  rw [Bundle.output,table_eq,roster_eq,upper_eq,joint_eq]
  change combine (packet R ρ c) (sourceRows p a)
    (reply (R.gens.map (R.action.prod σ.toPerm)) a b)
    (reply (R.gens.map (ρ.toPerm.prod σ.toPerm)) a b) = _
  rw [alignOutput]
  cases he : transporter R σ a b with
  | none =>
    rw [projected_none R σ a b R.action he]
    rfl
  | some z =>
    rw [projected_some R σ a b R.action he,projected_some R σ a b ρ.toPerm he]
    exact congrArg (List.cons true) (result_wire R p a c z.rep)

end GI.Graph.FirstPlans.Frame.Layers.Align
