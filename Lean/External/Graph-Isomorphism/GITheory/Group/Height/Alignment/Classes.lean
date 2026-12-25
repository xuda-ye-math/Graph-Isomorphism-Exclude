module

public import GITheory.Group.Height.Alignment.Mark

@[expose] public section

/-!
# Testing the whole selected class without centralizer generators

At a selected main projection the residual kernel of every row has
nontrivial image. The main and residual kernels of one row commute
modulo its full row kernel. Consequently the full kernel suffices to
decide linkage with a selected projection.
-/

namespace GI.Height.Alignment

open Function GI.Faithful.Linked Subgroup
open scoped commutatorElement

namespace Links

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] (L : Links K A)

theorem row_le (i : I) : (L.row i).ker ≤ (L.main i).ker := by
  intro x hx
  rw [MonoidHom.mem_ker,main,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]

theorem commutator_le (i : I) :
    ⁅(L.main i).ker,(L.remainder i).ker⁆ ≤ (L.row i).ker := by
  intro x hx
  have hh := commutator_le_inf (L.main i).ker (L.remainder i).ker hx
  exact L.joint i x hh.1 hh.2

variable {L} {i j : I}

theorem Selected.linked_iff (h : L.Selected i) (j : I) :
    (L.main j).ker = (L.main i).ker ↔ (L.row j).ker ≤ (L.main i).ker := by
  refine ⟨fun he => (L.row_le j).trans he.le,fun hr => h.2 j ?_⟩
  by_contra hn
  have ha := (L.block i).major _ ((L.main j).normal_ker.map _ (L.main_onto i))
    (fun he => hn ((Subgroup.map_eq_bot_iff _).mp he))
  have hb := (L.block i).major _ ((L.remainder j).normal_ker.map _ (L.main_onto i))
    (fun he => h.1 j ((Subgroup.map_eq_bot_iff _).mp he))
  have hu := (Subgroup.map_eq_bot_iff _).mpr ((L.commutator_le j).trans hr)
  rw [Subgroup.map_commutator] at hu
  have hp := Subgroup.commutator_mono ha hb
  have : Group.IsPerfect (innerImage (L.W i)) := (L.block i).inner_perfect
  rw [Subgroup.commutator_eq_self] at hp
  exact (inner_minimal ((L.block i).minimal h.marked) (L.block i).centerless).nontrivial
    (bot_unique (hp.trans hu.le))

def Related (L : Links K A) (i j : I) : Prop :=
  i = j ∨ (L.Selected i ∧ (L.main j).ker = (L.main i).ker)

theorem related_equivalence (L : Links K A) : Equivalence L.Related where
  refl _ := Or.inl rfl
  symm := by
    rintro _ _ (rfl|⟨h,he⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨h.transfer he.symm,he.symm⟩
  trans := by
    rintro _ _ _ (rfl|⟨h,he⟩) h'
    · exact h'
    rcases h' with rfl|⟨_,he'⟩
    · exact Or.inr ⟨h,he⟩
    exact Or.inr ⟨h,he'.trans he⟩

theorem Transport.related {H J : Type} [Group H] {B : J → Type} [∀ j, Group (B j)]
    {M : Links H B} (t : L.Transport M) (i j : I) :
    M.Related (t.index i) (t.index j) ↔ L.Related i j := by
  rw [Related,Related,t.index.injective.eq_iff,t.selected,t.linked]

end Links

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Fintype X] [DecidableEq X]
    {P : Projection G Q I X}

def Copies.sameClass (P : Projection G Q I X) (b : I → Bool)
    (l k : I → List P.top.ker) (order : List I) (i j : I) : Bool :=
  decide (i = j) || (select P b l k order i && (k j).all (centralizes P b l i))

namespace Schedule

variable [Finite G] {Φ : ℝ} (s : Schedule P Φ)
    (b : I → Bool) (hb : ∀ i, b i = true ↔ Marked (P.original.Factor i) Φ)
    (l : I → List P.top.ker) (hl : ∀ i, listGroup (l i) = residual (s.level i) P.top.ker)
    (k : I → List P.top.ker) (hk : ∀ i, listGroup (k i) = P.original.null i)
    (order : List I) (ho : ∀ i, i ∈ order)

include hb hl hk ho

theorem sameClass_iff (i j : I) :
    Copies.sameClass P b l k order i j = true ↔ s.links.Related i j := by
  rw [Copies.sameClass,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,
    s.select_iff b hb l hl k hk order ho,List.all_eq_true,Links.Related]
  apply or_congr Iff.rfl
  apply and_congr_right
  intro hi
  rw [hi.linked_iff]
  have he : (s.links.row j).ker = listGroup (k j) := (P.original.coordinate_ker j).trans (hk j).symm
  rw [he]
  constructor
  · intro h
    apply (Subgroup.closure_le _).mpr
    exact fun x hx => (s.centralizes_iff b hb l hl i x).mp (h x hx)
  exact fun h x hx => (s.centralizes_iff b hb l hl i x).mpr (h (Subgroup.subset_closure hx))

end Schedule

end GI.Height.Alignment
