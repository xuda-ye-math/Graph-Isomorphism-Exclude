module

public import GITheory.Group.Simple.PointLifts

@[expose] public section

/-!
# Testing after fixing a set of letters

The exact budget for s previously fixed letters is a smaller test
on any nonempty set of size less than 2^(k+1-s), where k is the
binary logarithm of the original degree. The bound handles degrees
between consecutive powers of two.
-/

namespace GI.RightAction.ShortTest

universe u w

def Smaller (T : Type w) [Group T] (n : ℕ) : Prop :=
  ∀ {A Y : Type u} [Group A] [Finite Y] (σ : RightAction A Y) (q : A →* T),
    Nat.card Y < n → Function.Surjective q → σ.toPerm.ker ≤ q.ker → σ.ShortTest q

variable {G X Y T : Type*} [Group G] [Group T] {ρ : RightAction G X} {p : G →* T}

theorem insert_test (s : Finset X) (σ : RightAction (ρ.atPoints s) Y)
    (i : Y → X) (hn : s.card + Nat.log 2 (Nat.card Y) ≤ Nat.log 2 (Nat.card X))
    (hi : ∀ g : ρ.atPoints s, ∀ y, ρ.act (i y) g.val = i y → σ.act y g = y)
    (h : σ.ShortTest (p.comp (ρ.atPoints s).subtype)) : ρ.ShortTest p := by
  classical
  obtain ⟨t,ht,hl,u,hu⟩ := h
  refine ⟨s ∪ t.image i,Finset.Nonempty.mono Finset.subset_union_right (ht.image i),?_,u,?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have hle := Finset.card_image_le (s := t) (f := i)
    omega
  · intro g hg
    have hm := (ρ.mem_atPoints _ g).mpr (fun x hx => hg x (Finset.mem_union_left _ hx))
    exact hu ⟨g,hm⟩ (fun a ha => hi _ a
      (hg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))))

theorem insert_block_test (s : Finset X) (B : Subgroup (ρ.atPoints s)) (σ : RightAction B Y)
    (i : Y → X) (hn : s.card + Nat.log 2 (Nat.card Y) ≤ Nat.log 2 (Nat.card X))
    (hb : ∀ g : ρ.atPoints s, ∀ y, ρ.act (i y) g.val = i y → g ∈ B)
    (hi : ∀ g : B, ∀ y, ρ.act (i y) g.val.val = i y → σ.act y g = y)
    (h : σ.ShortTest ((p.comp (ρ.atPoints s).subtype).comp B.subtype)) : ρ.ShortTest p := by
  classical
  obtain ⟨t,ht,hl,u,hu⟩ := h
  refine ⟨s ∪ t.image i,Finset.Nonempty.mono Finset.subset_union_right (ht.image i),?_,u,?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have hle := Finset.card_image_le (s := t) (f := i)
    omega
  · intro g hg
    let a : ρ.atPoints s := ⟨g,(ρ.mem_atPoints _ g).mpr
      (fun x hx => hg x (Finset.mem_union_left _ hx))⟩
    have hfix (y) (hy : y ∈ t) : ρ.act (i y) a.val = i y :=
      hg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
    obtain ⟨y,hy⟩ := ht
    exact hu ⟨a,hb a y (hfix y hy)⟩ (fun z hz => hi _ z (hfix z hz))

theorem small_budget {n s m : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hle : m < 2 ^ (Nat.log 2 n + 1 - s)) :
    m < n ∧ s + Nat.log 2 m ≤ Nat.log 2 n := by
  have hlt := Nat.log_lt_of_lt_pow hm.ne' hle
  have hn : n ≠ 0 := by intro he; rw [he,Nat.log_zero_right] at hlt; omega
  have hb := Nat.pow_log_le_self 2 hn
  have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 n + 1 - s ≤ Nat.log 2 n
    from by omega)
  exact ⟨hle.trans_le (ha.trans hb),by omega⟩

end GI.RightAction.ShortTest
