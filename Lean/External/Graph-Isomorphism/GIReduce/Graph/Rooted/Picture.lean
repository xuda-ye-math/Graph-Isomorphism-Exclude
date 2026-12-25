module

public import GIReduce.Graph.Rooted.Grid

@[expose] public section

/-!
# Expanding a layer in the original labels

The ambient labels may include unrelated components. Only neighbors of
a represented vertex need to be represented. This permits the two input
matrices to be used throughout a trial without a restriction or resort.
-/

namespace GI.Graph.Rooted

structure Picture where
  order : ℕ
  old : ℕ → ℕ
  adj : ℕ → ℕ → ℕ

namespace Picture

def oldDomain (p : Picture) : Domain := ⟨p.order, p.old⟩

def neighbors (p : Picture) (i : ℕ) : Domain := ⟨p.order, p.adj i⟩

def parents (p : Picture) (j : ℕ) : Domain :=
  ⟨p.order, fun i => if p.old i = 1 then p.adj i j else 0⟩

def next (p : Picture) : Picture :=
  {p with old := fun j => if p.old j = 1 then 1 else if (p.parents j).size = 0 then 0 else 1}

def fresh (p : Picture) : Domain :=
  ⟨p.order, fun i => if p.old i = 1 then 0 else p.next.old i⟩

def fiber (p : Picture) (i : ℕ) : Domain :=
  ⟨p.order, fun j => if p.old j = 1 then 0 else p.adj i j⟩

def arcs (p : Picture) : Domain :=
  ⟨p.order*p.order, fun z =>
    let i := row p.order z
    let j := col p.order z
    if p.old i = 1 then (p.fiber i).mask j else 0⟩

variable {V : Type} {G : SimpleGraph V} {R : Set V} {k : ℕ} {label : V → ℕ}

def vertexLabel (label : V → ℕ) {S : Set V} (v : S) := label v.val

def arcLabel (n : ℕ) (label : V → ℕ) (f : Flag G R k) :=
  cell n (label (origin f).val) (label (endpoint f).val)

/-- The old mask is exact. An adjacency row at a represented vertex
contains exactly the labels of its neighbors. -/
structure Represents (p : Picture) (G : SimpleGraph V) (R : Set V) (k : ℕ)
    (label : V → ℕ) : Prop where
  inj : Function.Injective label
  lt : ∀ v, label v < p.order
  seen : ∀ i, i < p.order → (p.old i = 1 ↔ ∃ v ∈ explored G R k, label v = i)
  edge : ∀ v j, j < p.order → (p.adj (label v) j = 1 ↔ ∃ u, G.Adj v u ∧ label u = j)

variable {p : Picture} (h : p.Represents G R k label)

theorem next_iff (p : Picture) (j : ℕ) :
    p.next.old j = 1 ↔ p.old j = 1 ∨ ∃ i < p.order, p.old i = 1 ∧ p.adj i j = 1 := by
  have eq : (p.parents j).size = 0 ↔ ¬ ∃ i < p.order, p.old i = 1 ∧ p.adj i j = 1 := by
    simp [Domain.size, Domain.rank, parents]
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    by_cases ho : p.old i = 1 <;> by_cases he : p.adj i j = 1 <;> simp [ho,he]
  by_cases e : p.old j = 1 <;> simp [next,e,eq]

namespace Represents

include h

theorem old : p.oldDomain.Shows (vertexLabel label (S := explored G R k)) :=
  ⟨h.inj.comp Subtype.val_injective, fun v => h.lt v.val, by
    intro i hi
    rw [show p.oldDomain.mask i = p.old i from rfl, h.seen i hi]
    exact ⟨by rintro ⟨v,hv,e⟩; exact ⟨⟨v,hv⟩,e⟩, by rintro ⟨v,e⟩; exact ⟨v.val,v.property,e⟩⟩⟩

theorem old_iff (v : V) : p.old (label v) = 1 ↔ v ∈ explored G R k := by
  rw [h.seen _ (h.lt v)]
  exact ⟨by rintro ⟨u,hu,e⟩; exact h.inj e ▸ hu, fun hv => ⟨v,hv,rfl⟩⟩

theorem adj (v u : V) : p.adj (label v) (label u) = 1 ↔ G.Adj v u := by
  rw [h.edge _ _ (h.lt u)]
  exact ⟨by rintro ⟨w,hw,e⟩; exact h.inj e ▸ hw, fun hu => ⟨u,hu,rfl⟩⟩

theorem degree (v : V) : (p.neighbors (label v)).size = color G v := by
  have hN : (p.neighbors (label v)).Shows (vertexLabel label (S := G.neighborSet v)) := by
    refine ⟨h.inj.comp Subtype.val_injective, fun u => h.lt u.val, fun i hi => ?_⟩
    change p.adj (label v) i = 1 ↔ _
    rw [h.edge _ _ hi]
    exact ⟨by rintro ⟨u,hu,e⟩; exact ⟨⟨u,hu⟩,e⟩, by rintro ⟨u,e⟩; exact ⟨u.val,u.property,e⟩⟩
  exact hN.size_eq.trans (Nat.card_coe_set_eq _)

theorem step : p.next.Represents G R (k+1) label := by
  refine ⟨h.inj,h.lt,fun j hj => ?_,h.edge⟩
  rw [next_iff,h.seen j hj]
  constructor
  · rintro (⟨v,hv,e⟩ | ⟨i,hi,ho,he⟩)
    · exact ⟨v,.inl hv,e⟩
    obtain ⟨v,hv,rfl⟩ := (h.seen i hi).mp ho
    obtain ⟨u,hu,e⟩ := (h.edge v j hj).mp he
    exact ⟨u,.inr ⟨v,hv,hu⟩,e⟩
  · rintro ⟨u,hu,rfl⟩
    rcases (mem_explored_succ ..).mp hu with hu | ⟨v,hv,e⟩
    · exact .inl ⟨u,hu,rfl⟩
    · exact .inr ⟨label v,h.lt v,(h.old_iff v).mpr hv,(h.adj v u).mpr e⟩

theorem fresh : p.fresh.Shows (vertexLabel label (S := frontier G R k)) := by
  refine ⟨h.inj.comp Subtype.val_injective, fun u => h.lt u.val, fun i hi => ?_⟩
  change (if p.old i = 1 then 0 else p.next.old i) = 1 ↔ _
  constructor
  · intro e
    split at e
    · contradiction
    rename_i ne
    obtain ⟨v,hv,rfl⟩ := (h.step.seen i hi).mp e
    exact ⟨⟨v,hv,(h.old_iff v).not.mp ne⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    rw [vertexLabel,ite_eq_right ((h.old_iff u.val).not.mpr u.property.2)]
    exact (h.step.old_iff u.val).mpr u.property.1

end Represents
end Picture
end GI.Graph.Rooted
