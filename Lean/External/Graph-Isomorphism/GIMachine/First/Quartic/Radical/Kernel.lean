module

public import GIMachine.First.Quartic.Radical.Action

@[expose] public section

/-!
# The common centralizer from the numbered action

Stabilize the auxiliary permutation domain pointwise, with the original
faithful domain as a final base. Compress in the original representation
to obtain the exact ordered list used by the radical state.
-/

namespace GI.RAM.First.Quartic

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Chart

theorem centralizer (r : Rates) {α : Type} {Γ : Context α}
    (z : α → Job) (K : ∀ i, Node (z i).x)
    (hx : Affine.Chart.Input Γ z) (hK : Image.Given Γ (fun i => (z i).x) K)
    (hP : Num Γ (fun i => GI.Quartic.requestScale (z i).d)) :
    Image.Given Γ (fun i => (z i).x) (fun i =>
      (Radical.Column.locate (Fixed.Quartic.locator r (z i).d) (z i).step).1.centralize (K i)) := by
  let c := fun i => Chart.listed (z i)
  have hz := Seed.run z hx
  obtain ⟨hm,ht⟩ := Chart.images z hz (Chart.order z hz hP) K hK
  have result := Atom.Pointwise.kernelList (fun i => (z i).view) (fun i => (K i).gens)
    (Y := fun i => Fin (c i).degree) (fun i => (c i).space.action) (fun i => Equiv.refl _)
    (fun i => List.finRange (c i).degree) (fun _ => List.map_id _) hx.data.size hK hm ht
  apply Word.congr (result.compressed hx.data.size)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact Window.compress_map (z i).x.P.subtype (z i).x.P.subtype_injective
    (Fibers.member_spec (z i).x.base) groupMember_spec _

end GI.RAM.First.Quartic
