module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Rows.Estimates
public import GIReduce.Bound.Ordinary.Enlarge.Side

@[expose] public section

/-!
# An aligned side supplements the inner power on every row

It suffices that the side and the ambient subgroup agree modulo
the whole assembled witness. This also covers a stage in which
some of the earlier parts have already been divided out.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Faithful.Linked Subgroup

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool)
    (r : x.Row b) (h : x.Contains b)

theorem inner_of_witness (g : x.S) (hg : g.val.val ∈ F.Total) :
    x.rowMap b r g ∈ x.core b r h :=
  x.inner_of_terminal b r h g ((F.witnessSlice_iff (x.place g)).mp hg (x.slot b r))

theorem row_map_part (r : x.Row b) :
    ((x.includePart b h).range).map (x.rowMap b r) = x.core b r h := by
  rw [core,inner,MonoidHom.range_comp]

variable (A : (x.presented b).Side)

def Aligned : Prop := x.D ≤ A.group.map x.D.subtype ⊔ F.Total

theorem row_side :
    A.row r = (A.group.subgroupOf x.S).map (x.rowMap b r) :=
  A.row_eq r

theorem split_aligned (ha : x.Aligned b A) (g : x.S) :
    ∃ u : x.S, u.val ∈ A.group ∧ ∃ v : x.S, v.val.val ∈ F.Total ∧ u*v = g := by
  obtain ⟨_,⟨a,ha',rfl⟩,y,hy,he⟩ := mem_sup_of_normal_right.mp (ha g.val.property)
  change a.val * y = g.val.val at he
  have hd : y ∈ x.D :=
    (mul_mem_cancel_left a.property).mp (he.symm ▸ g.val.property)
  let v : x.S := ⟨⟨y,hd⟩,(x.kernel_iff _).mpr (F.witnessSlice_le hy)⟩
  have hu : a ∈ x.S :=
    (mul_mem_cancel_right v.property).mp
      (show a * v.val ∈ x.S from (show a * v.val = g.val from Subtype.ext he).symm ▸ g.property)
  exact ⟨⟨a,hu⟩,ha',v,hy,Subtype.ext (Subtype.ext he)⟩

theorem supplement (ha : x.Aligned b A) :
    A.row r ⊔ x.core b r h = ⊤ := by
  rw [x.row_side b r A]
  apply top_unique
  intro y _
  obtain ⟨g,rfl⟩ := x.rowMap_onto b r y
  obtain ⟨u,hu,v,hv,rfl⟩ := x.split_aligned b A ha g
  rw [map_mul]
  let Z : Subgroup (x.P b r) := (A.group.subgroupOf x.S).map (x.rowMap b r)
  have hl : Z ≤ Z ⊔ x.core b r h := le_sup_left
  have hr : x.core b r h ≤ Z ⊔ x.core b r h := le_sup_right
  exact Subgroup.mul_mem _ (hl ⟨u,hu,rfl⟩) (hr (x.inner_of_witness b r h v hv))

theorem first_side_task (r : x.Row false) (h : x.Contains false)
    (A : (x.presented false).Side) (ha : x.Aligned false A)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {c : ℕ} (hc : c ≤ 16255)
    (ho : mass (Simple.Outer (x.T false r)) ≤ c * mass (x.T false r))
    (hne : A.row r ≠ ⊤) (hnt : Nontrivial (A.row r)) :
    potential (A.row r) + 1/2^15 ≤ F.taskPotential :=
  x.first_task models estimates r h hc ho (x.supplement false r h A ha) hne hnt

end GI.Faithful.Ordinary.Frame.RowSource
