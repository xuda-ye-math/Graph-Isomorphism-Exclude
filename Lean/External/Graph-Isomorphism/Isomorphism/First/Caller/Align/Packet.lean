module

public import Isomorphism.First.Caller.Align.Interface
public import GIMachine.First.Align.Roster
public import GIMachine.First.Align.Restriction

@[expose] public section

/-!
# From the hierarchy context to three coordinated actions

Only two projected headers occur on the wire. The third action pair
in the proof is determined pointwise by those two visible projections.
The filtered source positions have exactly the hierarchy's numbering.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Align

open GI.RAM GI.Tables GI.RAM.First.Align
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m) (c : Cells G n)

def bundle : Bundle where
  s := s
  n := n
  m := m
  a := a
  b := b
  labels i := (p.parent i).val
  generators := R.gens.map fun g => (R.action g,ρ.toPerm g,σ.toPerm g)
  cells i j := (c i j).map (GeneratorCoset.project R.action)

theorem upper_eq : (bundle R p a b c).upper = columns R σ := by
  simp only [Bundle.upper,bundle,List.map_map]
  rfl

theorem lower_eq : (bundle R p a b c).lower = columns R ρ := by
  simp only [Bundle.lower,bundle,List.map_map]
  rfl

theorem joint_eq : (bundle R p a b c).joint = R.gens.map (ρ.toPerm.prod σ.toPerm) := by
  simp only [Bundle.joint,bundle,List.map_map]
  rfl

theorem table_eq : (bundle R p a b c).table = packet R ρ c := by
  rw [Bundle.table,lower_eq]
  rfl

theorem wire_eq : (bundle R p a b c).wire = alignInput R p a b c := by
  rw [Bundle.wire,upper_eq]
  change Codec.nat.put a.val ++ (Codec.nat.put b.val ++
    (header R σ ++ (legend p ++ (bundle R p a b c).table.encode))) = _
  rw [table_eq]
  rfl

theorem roster_eq : (bundle R p a b c).roster = sourceRows p a := by
  let z := bundle R p a b c
  have he (i : Fin n) : First.Parent.lookup z.data.wire i.val = (p.parent i).val :=
    z.data.lookup_eq i
  change points n (First.Parent.lookup z.data.wire) a.val =
    (((List.finRange n).filter (fun i => decide (p.parent i = a))).map Fin.val)
  rw [points_filter]
  simp only [he,Fin.val_inj]

end GI.Graph.FirstPlans.Frame.Layers.Align
