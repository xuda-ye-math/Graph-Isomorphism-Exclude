module

public import GITheory.Table.Subset.Basic

@[expose] public section

/-!
# Two half-size subset coordinates

Unions are equivariant and cover the full domain of twice the size.
They need not give unique representations. A single group element is
required to satisfy every coordinate pair, so duplication is harmless.
-/

namespace GI.Tables.Subset

variable {G X : Type*} [Group G] (ρ : RightAction G X)
  (T : Table G (Finset X))

def Match (k : ℕ) : Set G :=
  {g | ∀ i : Finset X, i.card ≤ k → g ∈ T i ((action ρ).act i g)}

def Good (k : ℕ) : Prop :=
  ∀ ⦃i i' j j' : Finset X⦄, i.card ≤ k → i'.card ≤ k → j.card ≤ k → j'.card ≤ k →
    ∀ ⦃g h l : G⦄, g ∈ T i j → h ∈ T i' j → l ∈ T i' j' → g*h⁻¹*l ∈ T i j'

variable [DecidableEq X] {m : ℕ}

def inner (i j : Finset X) : Table G (Finset X) :=
  fun a b => T (i ∪ a) (j ∪ b)

theorem union_card {i j : Finset X} (hi : i.card ≤ m) (hj : j.card ≤ m) :
    (i ∪ j).card ≤ 2*m :=
  (Finset.card_union_le i j).trans ((Nat.add_le_add hi hj).trans_eq (Nat.two_mul m).symm)

theorem inner_good (h : Good T (2*m)) {i j : Finset X} (hi : i.card ≤ m) (hj : j.card ≤ m) :
    Good (inner T i j) m :=
  fun _ _ _ _ ha hb hc hd => @h _ _ _ _ (union_card hi ha) (union_card hi hb)
    (union_card hj hc) (union_card hj hd)

def outer (m : ℕ) : Table G (Finset X) := fun i j => Match ρ (inner T i j) m

theorem outer_good (h : Good T (2*m)) : Good (outer ρ T m) m := by
  intro i i' j j' hi hi' hj hj' g a b hg ha hb s hs
  let q := (action ρ).act s g
  let u := (action ρ).act q a⁻¹
  have hq : q.card ≤ m := (card_act ρ s g).trans_le hs
  have hu : u.card ≤ m := (card_act ρ q a⁻¹).trans_le hq
  have he : a ∈ T (i' ∪ u) (j ∪ q) := by
    simpa only [inner,u,RightAction.inv_act] using ha u hu
  rw [RightAction.act_mul,RightAction.act_mul]
  exact h (union_card hi hs) (union_card hi' hu) (union_card hj hq)
    (union_card hj' ((card_act ρ u b).trans_le hu)) (hg s hs) he (hb u hu)

theorem halve (s : Finset X) (hs : s.card ≤ 2*m) :
    ∃ i j : Finset X, i.card ≤ m ∧ j.card ≤ m ∧ i ∪ j = s := by
  obtain ⟨i,hi,he⟩ := Finset.exists_subset_card_eq (s := s) (Nat.min_le_left s.card m)
  refine ⟨i,s \ i,he.trans_le (Nat.min_le_right _ _),?_,Finset.union_sdiff_of_subset hi⟩
  rw [Finset.card_sdiff_of_subset hi,he]
  omega

theorem grouping (m : ℕ) : Match ρ (outer ρ T m) m = Match ρ T (2*m) := by
  ext g
  constructor
  · intro h s hs
    obtain ⟨i,j,hi,hj,rfl⟩ := halve s hs
    rw [act_union]
    exact h i hi j hj
  · intro h i hi j hj
    have hp := h (i ∪ j) (union_card hi hj)
    rw [act_union] at hp
    exact hp

end GI.Tables.Subset
