module

public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# Computing on paired generators

The input consists of two faithful permutation domains and a list
generating all pairs with equal images. The computational definitions
need no access to either abstract homomorphism. They use only the
permutation actions and lists.
-/

namespace GI.Paired

variable {G H S X Y : Type*} [Group G] [Group H] [Group S]
  (ρ : RightAction G X) (σ : RightAction H Y)

/-- Independent actions of a product group on two disjoint domains. -/
def action : RightAction (G × H) (X ⊕ Y) :=
  (ρ.comap (MonoidHom.fst G H)).sum (σ.comap (MonoidHom.snd G H))

variable (xs : List X) (ys : List Y)
  (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
  (hρ : Function.Injective ρ.toPerm) (hσ : Function.Injective σ.toPerm)

include hx hy hρ hσ in
theorem base (K : Subgroup (G × H)) :
    Sift.IsBase (action ρ σ) (ys.map Sum.inr ++ xs.map Sum.inl) K := by
  apply RightAction.sum_base _ _ _ _ hx hy
  intro p h₁ h₂
  exact Prod.ext (ρ.eq_of_act_eq hρ fun x => (h₁ x).trans (ρ.act_one x).symm)
    (σ.eq_of_act_eq hσ fun y => (h₂ y).trans (σ.act_one y).symm)

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (pairs : List (G × H))

def kernelList : List G :=
  (Sift.fastPointwise (action ρ σ) (ys.map Sum.inr) (xs.map Sum.inl) pairs).map Prod.fst

def imageList : List H := pairs.map Prod.snd

/-- The first projection of the recovered pair is a lift whenever the
target has any lift. -/
def lift (y : H) : G :=
  (Sift.recover (action ρ σ) (ys.map Sum.inr) (xs.map Sum.inl) pairs (1, y)).1

/-- Lift every subgroup generator, then adjoin the full kernel. -/
def pullList (t : List H) : List G :=
  t.map (lift ρ σ xs ys pairs) ++ kernelList ρ σ xs ys pairs

variable {f : G →* S} {q : H →* S} (hp : listGroup pairs = equalPairs f q)

include hp in
theorem imageList_correct : listGroup (imageList pairs) = f.range.comap q := by
  change listGroup (pairs.map (MonoidHom.snd G H)) = _
  rw [listGroup_map, hp, equalPairs_image]

include hx hy hρ hσ

theorem kernelList_length :
    (kernelList ρ σ xs ys pairs).length ≤
      pairs.length + (ys.length + xs.length) * (Fintype.card X + Fintype.card Y) := by
  simpa only [kernelList, List.length_map, Fintype.card_sum] using
    Sift.fastPointwise_length _ _ _ (base ρ σ xs ys hx hy hρ hσ (listGroup pairs))

include hp

theorem kernelList_correct : listGroup (kernelList ρ σ xs ys pairs) = f.ker := by
  let t := Sift.fastPointwise (action ρ σ) (ys.map Sum.inr) (xs.map Sum.inl) pairs
  have ht : listGroup t = listGroup pairs ⊓ (MonoidHom.snd G H).ker := by
    ext p
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, Sift.fastPointwise_correct _ _ _
      (base ρ σ xs ys hx hy hρ hσ _), List.forall_mem_map]
    apply and_congr_right
    intro _
    change (∀ y ∈ ys, Sum.inr (α := X) (σ.act y p.2) = Sum.inr y) ↔ p.2 = 1
    constructor
    · intro h
      exact σ.eq_of_act_eq hσ fun y => (Sum.inr.inj (h y (hy y))).trans (σ.act_one y).symm
    · intro h y _
      rw [h, σ.act_one]
  change listGroup (t.map (MonoidHom.fst G H)) = _
  rw [listGroup_map, ht, hp, equalPairs_kernel]

theorem lift_correct (y : H) (hy' : q y ∈ f.range) :
    f (lift ρ σ xs ys pairs y) = q y := by
  obtain ⟨x, hxy⟩ := hy'
  have hpair : (x, y) ∈ listGroup pairs := by rw [hp]; exact hxy
  have hb := base ρ σ xs ys hx hy hρ hσ (listGroup pairs)
  let p := Sift.recover (action ρ σ) (ys.map Sum.inr) (xs.map Sum.inl) pairs (1, y)
  have hp' : p ∈ listGroup pairs := Sift.recover_mem _ _ _ hb _
  rw [hp, mem_equalPairs] at hp'
  have he : ∀ t ∈ ys.map (Sum.inr (α := X)),
      (action ρ σ).act t p = (action ρ σ).act t (1, y) := by
    apply Sift.recover_agrees _ _ _ hb hpair
    rw [List.forall_mem_map]
    exact fun _ _ => rfl
  have h₂ : p.2 = y := σ.eq_of_act_eq hσ fun t =>
    Sum.inr.inj (he _ (List.mem_map_of_mem (hy t)))
  exact hp'.trans (congrArg q h₂)

/-- A range test requires just the generated projection. The lift proof
ensures that a positive test supplies an actual preimage. -/
theorem image_iff_lift (y : H) :
    y ∈ listGroup (imageList pairs) ↔ f (lift ρ σ xs ys pairs y) = q y := by
  rw [imageList_correct pairs hp]
  exact ⟨lift_correct ρ σ xs ys hx hy hρ hσ pairs hp y, fun h => ⟨_, h⟩⟩

theorem pullList_correct (t : List H) (ht : ∀ y ∈ t, q y ∈ f.range) :
    listGroup (pullList ρ σ xs ys pairs t) = (listGroup (t.map q)).comap f := by
  have he : (t.map (lift ρ σ xs ys pairs)).map f = t.map q := by
    rw [List.map_map]
    exact List.map_congr_left fun y h => lift_correct ρ σ xs ys hx hy hρ hσ pairs hp y (ht y h)
  rw [pullList, listGroup_append, kernelList_correct ρ σ xs ys hx hy hρ hσ pairs hp,
    ← Subgroup.comap_map_eq, ← listGroup_map, he]

end GI.Paired
