module

public import GIReduce.LogSquared.Positions.ChartLight

@[expose] public section

/-!
# Testing every local arrow in the light part of the listed layout
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

def cells (A : Layout G X ι) (w : ι → ℕ) (u : ℕ) (i : ι) :=
  Finset.univ.filter (fun x : Light A w u => A.color x.val = i)

def band (i : ι) : Band (light D η) where
  E := (D.chart i).F
  V := space D i
  cells := cells A w u i
  closed g x := by
    simp only [cells,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (congrArg (fun t => t = i) (color D η g x.val)).to_iff
  localAction := localAction D i

theorem detects (g : S) (x : Light A w u)
    (hx : (light D η g).outer x = x) (hn : (light D η g).base x ≠ 1) :
    ∃ i, (band D η i).Seen g x := by
  let i := A.color x.val
  have hm : x ∈ (band D η i).cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hb : (light D η g).base x ∈ D.lifted.locals i := D.lifted.local_mem (η g) x.val
  obtain ⟨v,hv⟩ := read D i hb hn
  exact ⟨i,(band D η i).local_seen (x := ⟨x,hm⟩) hx v hv⟩

omit [DecidableEq X] in
theorem card_light {A : Layout G X ι} {w : ι → ℕ} (hu : Fintype.card X ≤ u) : Fintype.card (Light A w u) ≤ u :=
  (Fintype.card_subtype_le _).trans hu

theorem small (hu : Fintype.card X ≤ u) (i : ι) :
    Nat.card (band D η i).pure ≤ 2^level u := by
  by_cases hi : w i < Nat.clog 2 (u+2)
  · exact (band D η i).small ((Finset.card_le_univ _).trans (card_light hu)) (vectors D i) hi.le
  have h : IsEmpty (band D η i).cells := by
    constructor
    intro x
    apply hi
    have he : A.color x.val.val = i := (Finset.mem_filter.mp x.property).2
    rw [← he]
    exact x.val.property
  have : IsEmpty (band D η i).pure := by
    constructor
    rintro ⟨_,⟨⟨x,_⟩,rfl⟩⟩
    exact isEmptyElim x
  simp

abbrev modules := Band.induced (band D η)

theorem control [Fintype ι] (hu : Fintype.card X ≤ u) :
    Control (modules D η) (light D η) (level u) :=
  Band.control _ (card_light hu) (small D η hu) (local_size D η) (detects D η)

end Chart

end Mixed
end GI.LogSquared.Positions
end

