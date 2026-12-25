module

public import GIReduce.Table.Label.Prepare
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Indices
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Entries

@[expose] public section

/-!
# Preserving the order of the layers of a chief series

The retained positions occur in increasing order. Mapping out the
subtype proof gives the very list used by the finite-set procedure.
The two complementary masks include every layer, also in dimension one.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Effective

open GI.Tables.Label
open scoped Classical

namespace Sublist

variable {n : ℕ} (q : Fin n → Prop)

def mask := Finset.univ.filter q

theorem marked (i : Fin n) : i ∈ mask q ↔ q i := by
  simp [mask]

def orderOf : List {i // q i} :=
  ((order n).inside (mask q)).attach.map fun z =>
    ⟨z.val,(marked q _).mp (((order n).mem_inside _ _).mp z.property)⟩

theorem values : (orderOf q).map Subtype.val = (order n).inside (mask q) := by
  rw [orderOf,List.map_map]
  exact List.attach_map_subtype_val _

theorem listing : Listing (orderOf q) := by
  have hd : ((orderOf q).map Subtype.val).Nodup := (values q).symm ▸ (order n).inside_nodup _
  refine ⟨List.Nodup.of_map _ hd,fun x => ?_⟩
  have hx : x.val ∈ (orderOf q).map Subtype.val := by
    rw [values,(order n).mem_inside,marked]
    exact x.property
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
  rwa [← Subtype.ext he]

end Sublist

end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Affine.Frame.Chief

open GI.ChiefStep GI.Vector.Coordinates.Decompose.Effective

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

def moving (i : Fin C.n) := 2 ≤ C.nativeDim i ∧
  Group.IsPerfect (sectionGroup (C.lower i).group (C.upper i).group)

def lineSlots : List C.otherSlots := Sublist.orderOf (fun i => ¬ C.moving i)

def factorSlots : List C.ActivePerfect := Sublist.orderOf C.moving

theorem lineSlots_spec : Listing C.lineSlots := Sublist.listing _

theorem factorSlots_spec : Listing C.factorSlots := Sublist.listing _

end GI.Vector.Affine.Frame.Chief
