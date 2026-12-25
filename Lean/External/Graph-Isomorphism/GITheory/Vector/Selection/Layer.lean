module

public import GITheory.Vector.Selection.Large
public import GITheory.Table.Layer

@[expose] public section

/-!
# Extracting parents from a layer of an orbit hierarchy

The leaf labels are sets of original positions. They remain unchanged
throughout later selections. Moving a parent transports each child's
leaf set to one of the children of the new parent.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

open GI.Tables

variable {n m d D : ℕ} {α : RightAction G (Fin n)} {β : RightAction G (Fin m)}

structure Labels (ρ : RightAction G X) (α : RightAction G (Fin n)) where
  cell : Fin n → Finset X
  moves : ∀ i g, cell (α.act i g) = (action ρ).act (cell i) g

namespace Labels

variable (a : Labels ρ α)

def total := Finset.univ.biUnion a.cell

theorem mem_total (x : X) : x ∈ a.total ↔ ∃ i, x ∈ a.cell i := by
  simp [total]

variable (p : Layer α β)

def parent (i : Fin m) : Site ρ where
  arity := (p.children i).points.length
  stab := β.stabilizer i
  children j := a.cell ((p.children i).atRow j)
  moves := (p.children i).action
  equivariant j g := by
    rw [(p.children i).equivariant]
    exact a.moves _ g.val

def parents : List (Site ρ) := (List.finRange m).map (a.parent p)

omit [DecidableEq X] in
theorem parent_mem (i : Fin m) : a.parent p i ∈ a.parents p :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

omit [DecidableEq X] in
theorem parents_closed : Closed (a.parents p) := by
  intro v hv g
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  refine ⟨_,a.parent_mem p (β.act i g),?_⟩
  intro j
  change (p.children i).Index at j
  obtain ⟨k,hk⟩ := p.child_index (β.act i g) (x := α.act ((p.children i).atRow j) g)
    (by rw [p.respects,p.parent_at])
  exact ⟨k,(congrArg a.cell hk).trans (a.moves _ g)⟩

omit [DecidableEq X] in
theorem parents_priced (hd : 5 ≤ d) (hg : Sizes d G) (hm : m ≤ D)
    (hp : ∀ i, (p.children i).action.Primitive) : ∀ v ∈ a.parents p, Priced d D v := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  constructor
  · exact (index_stabilizer β i).trans ((Nat.card_fin m).le.trans hm)
  · intro h
    exact primitive_price (p.children i).action hd h (hg.subgroup _) (hp i)

def aboveCell (i : Fin m) := Finset.univ.biUnion (a.parent p i).children

theorem mem_above (i : Fin m) (x : X) :
    x ∈ a.aboveCell p i ↔ ∃ j, p.parent j = i ∧ x ∈ a.cell j := by
  simp only [aboveCell,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,p.parent_at i j,hj⟩
  · rintro ⟨j,hj,hx⟩
    obtain ⟨k,rfl⟩ := p.child_index _ hj
    exact ⟨k,hx⟩

def above : Labels ρ β where
  cell := a.aboveCell p
  moves i g := by
    ext x
    rw [a.mem_above,mem_act]
    constructor
    · rintro ⟨j,hj,hx⟩
      have he : x ∈ (action ρ).act (a.cell (α.act j g⁻¹)) g := by rw [← a.moves,α.inv_act]; exact hx
      obtain ⟨y,hy,rfl⟩ := (mem_act _).mp he
      exact ⟨y,(a.mem_above _ _ _).mpr ⟨_,by rw [p.respects,hj,β.act_inv],hy⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨j,hj,hx⟩ := (a.mem_above _ _ _).mp hy
      exact ⟨α.act j g,by rw [p.respects,hj],by rw [a.moves]; exact act_mem _ hx _⟩

theorem above_total : (a.above p).total = a.total := by
  ext x
  simp only [mem_total,above,mem_above]
  exact ⟨fun ⟨_,j,_,h⟩ => ⟨j,h⟩,fun ⟨j,h⟩ => ⟨_,j,rfl,h⟩⟩

end Labels
end GI.Selection
