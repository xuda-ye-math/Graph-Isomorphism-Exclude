module

public import GITheory.Group.Height.Alignment.Slot
public import GITheory.Group.Cover

@[expose] public section

/-!
# Generating the independent denominator

Lift generators of the selected products to the old kernel. Embed
each lift at its single row using the existing patch operation.
No agreement between the lifts on different rows is necessary.
-/

namespace GI.Height.Alignment

open Function GI.Faithful.Linked Subgroup

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] {P : Projection G Q I X}

namespace Copies

noncomputable def embed (P : Projection G Q I X) (i : I) : P.original.Factor i →* P.hull :=
  P.read.ker.subtype.comp ((P.patch i).range.subtype.comp (patch P i).toMonoidHom)

theorem embed_original (P : Projection G Q I X) (i : I) :
    (embed P i).comp (P.original.coordinate i) = P.embedAt i := by
  exact MonoidHom.ext fun _ => rfl

theorem embed_rows (P : Projection G Q I X) (i : I) (y : P.read.ker) :
    embed P i (rows P y i) = (P.patch i y).val :=
  congrArg (fun z : (P.patch i).range => z.val.val) (patch_rows P i y)

def relations (P : Projection G Q I X) (order : List I) (l : I → List P.top.ker) :=
  order.flatMap fun i => (l i).map (P.embedAt i)

theorem relations_length (P : Projection G Q I X) (order : List I) (l : I → List P.top.ker) :
    (relations P order l).length = (order.map fun i => (l i).length).sum := by
  induction order with
  | nil => rfl
  | cons i t ih =>
    rw [relations,List.flatMap_cons,List.length_append,List.length_map,← relations,ih,
      List.map_cons,List.sum_cons]

end Copies

namespace Schedule

variable [Finite G] {Φ : ℝ} (s : Schedule P Φ)

theorem removed_iff (y : P.read.ker) :
    y ∈ s.removed ↔ ∀ i, Copies.rows P y i ∈ s.links.removed i := by
  change Copies.rows P y ∈ s.links.denominator ↔ _
  rw [← s.links.encode_ker,MonoidHom.mem_ker,funext_iff]
  exact forall_congr' fun _ => QuotientGroup.eq_one_iff _

theorem embed_le (i : I) :
    (s.links.removed i).map (Copies.embed P i) ≤ s.denominator := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨y,hy,_⟩ := Copies.single P i v
  rw [← hy,Copies.embed_rows,← QuotientGroup.eq_one_iff]
  change s.slot i y = 1
  rw [s.slot_iff]
  exact (QuotientGroup.eq_one_iff _).mpr (show Copies.rows P y i ∈ s.links.removed i by rw [hy]; exact hv)

variable [Finite I]

theorem denominator_eq : s.denominator = ⨆ i, (s.links.removed i).map (Copies.embed P i) := by
  refine le_antisymm ?_ (iSup_le s.embed_le)
  rintro _ ⟨y,hy,rfl⟩
  let B := ⨆ i, (s.links.removed i).map (Copies.embed P i)
  apply P.assemble (B.comap P.read.ker.subtype) y
  intro i
  exact le_iSup (fun j => (s.links.removed j).map (Copies.embed P j)) i
    (show (P.patch i y).val ∈ (s.links.removed i).map (Copies.embed P i) from
      ⟨_,(s.removed_iff y).mp hy i,Copies.embed_rows P i y⟩)

theorem relations_eq (order : List I) (ho : ∀ i, i ∈ order) (l : I → List P.top.ker)
    (hl : ∀ i, (listGroup (l i)).map (P.original.coordinate i) = s.links.removed i) :
    listGroup (Copies.relations P order l) = s.denominator := by
  rw [s.denominator_eq]
  have he (i : I) :
      (s.links.removed i).map (Copies.embed P i) = listGroup ((l i).map (P.embedAt i)) := by
    rw [← hl,listGroup_map]
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  simp only [he]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    exact le_iSup (fun j => listGroup ((l j).map (P.embedAt j))) i (Subgroup.subset_closure hi)
  refine iSup_le fun i => (Subgroup.closure_le _).mpr ?_
  intro g hg
  exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i,ho i,hg⟩)

end Schedule
end GI.Height.Alignment
