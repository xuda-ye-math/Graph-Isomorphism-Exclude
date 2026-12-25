module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Layout
public import GIReduce.Bound.Height.Rows.Numbering

@[expose] public section

/-!
# Width and numbering of a direct chart

The top slot can be larger than any ordinary slot. Its size is
charged by the top domain retained in the mixed state.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful Subgroup

variable {H : Type} {Q : Type*} {I : Type} [Group H] [Group Q] {n : ℕ}

variable {C : Chart H Q I n} [DecidableEq I] {G : Type*} [Group G]
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (L : C.Layout) (h : C.Valid q π e)

def Layout.Bounded (w m : ℕ) : Prop :=
  ∀ i, Nat.card {y // L.owner y = i} ≤ max w m

omit [DecidableEq I] in
theorem Layout.bounded (m : ℕ) : L.Bounded n m := by
  intro i
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    ((Nat.card_fin _).le.trans (le_max_left _ _))

variable (hl : L.Linked h)

include hl in
theorem Layout.Linked.count (p : ∀ i, Nontrivial (K i)) : Nat.card I ≤ n := by
  classical
  have ex (i : I) : ∃ y, L.owner y = some i := by
    by_contra hx
    obtain ⟨a,ha⟩ := exists_ne (1 : K i)
    obtain ⟨k,rfl⟩ := h.entry_onto i a
    exact ha (hl.pointwise i k (fun y hy => (hx ⟨y,hy⟩).elim))
  choose f hf using ex
  refine (Nat.card_le_card_of_injective f ?_).trans_eq (Nat.card_fin _)
  intro i j hij
  exact Option.some.inj ((hf i).symm.trans ((congrArg L.owner hij).trans (hf j)))

variable (C : Chart H Q I n)

def slotList := none :: C.rows.map some

def slotCount := C.slotList.dedup.length

def slotIndex : Option I ≃ Fin C.slotCount :=
  GI.Faithful.Rows.rank C.slotList (by
    rintro (_ | i)
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,C.complete i,rfl⟩))

theorem slotCount_eq [Fintype I] : C.slotCount = Nat.card I + 1 := by
  rw [← Nat.card_fin C.slotCount,Nat.card_congr C.slotIndex.symm,
    Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]

end GI.Abelian.Preliminary.Cover.Chart
