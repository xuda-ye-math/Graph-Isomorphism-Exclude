module

public import GITheory.Group.Cover

@[expose] public section

/-!
# Primitive block actions

An invariant equivalence relation represents a system of blocks. A maximal
proper one gives a primitive action on its classes. Transitivity makes the
classes equinumerous. The identity relation is permitted when the original
action is already primitive.
-/

namespace GI.RightAction

variable {G X : Type*} [Group G] {ρ : RightAction G X} {r : Setoid X}

def Transitive (ρ : RightAction G X) : Prop := ∀ a b, ∃ g, ρ.act a g = b

def Invariant (ρ : RightAction G X) (r : Setoid X) : Prop :=
  ∀ ⦃a b⦄, r a b → ∀ g, r (ρ.act a g) (ρ.act b g)

structure Primitive (ρ : RightAction G X) : Prop where
  transitive : ρ.Transitive
  nontrivial : Nontrivial X
  partitions : ∀ r, ρ.Invariant r → r = ⊥ ∨ r = ⊤

structure MaximalPartition (ρ : RightAction G X) (r : Setoid X) : Prop where
  invariant : ρ.Invariant r
  proper : r ≠ ⊤
  maximal : ∀ s, ρ.Invariant s → s ≠ ⊤ → r ≤ s → s ≤ r

theorem invariant_bot (ρ : RightAction G X) : ρ.Invariant ⊥ := by
  intro a b h g
  exact congrArg (fun x => ρ.act x g) (show a = b from h)

/-- Existence needs only finiteness and two distinct points. -/
theorem exists_maximalPartition (ρ : RightAction G X) [Finite X] [Nontrivial X] :
    ∃ r, ρ.MaximalPartition r := by
  have : Finite (Setoid X) := Finite.of_injective
    (fun r : Setoid X => {p : X × X | r p.1 p.2}) (by
      intro r s e
      exact Setoid.ext fun a b => Set.ext_iff.mp e (a, b))
  let U := {r : Setoid X | ρ.Invariant r ∧ r ≠ ⊤}
  have hne : (⊥ : Setoid X) ≠ ⊤ := by
    obtain ⟨a, b, h⟩ := exists_pair_ne X
    exact fun he => h (Setoid.eq_top_iff.mp he a b)
  obtain ⟨r, ⟨hr, hp⟩, hm⟩ := (Set.toFinite U).exists_maximal ⟨⊥, ρ.invariant_bot, hne⟩
  exact ⟨r, hr, hp, fun _ h h' => hm ⟨h, h'⟩⟩

/-- The induced action is defined on the quotient itself, so different
representatives of a block cannot affect its image. -/
def onBlocks (ρ : RightAction G X) (r : Setoid X) (hr : ρ.Invariant r) :
    RightAction G (Quotient r) where
  act a g := Quotient.map (sa := r) (sb := r) (fun x => ρ.act x g)
    (fun _ _ h => hr h g) a
  act_one a := by
    induction a using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk r) (ρ.act_one x)
  act_mul a g h := by
    induction a using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk r) (ρ.act_mul x g h)

@[simp] theorem onBlocks_mk (hr : ρ.Invariant r) (x : X) (g : G) :
    (ρ.onBlocks r hr).act (Quotient.mk r x) g = Quotient.mk r (ρ.act x g) := rfl

theorem Transitive.onBlocks (ht : ρ.Transitive) (hr : ρ.Invariant r) :
    (ρ.onBlocks r hr).Transitive := by
  intro a b
  induction a, b using Quotient.inductionOn₂ with
  | _ x y =>
    obtain ⟨g, rfl⟩ := ht x y
    exact ⟨g, rfl⟩

theorem MaximalPartition.nontrivial (hm : ρ.MaximalPartition r) :
    Nontrivial (Quotient r) := by
  by_contra! h
  exact hm.proper (Setoid.eq_top_iff.mpr fun x y =>
    Quotient.exact (Subsingleton.elim (Quotient.mk r x) (Quotient.mk r y)))

/-- Every partition of the quotient pulls back to a coarsening. A proper
one therefore has to pull back to the original partition. -/
theorem MaximalPartition.primitive (hm : ρ.MaximalPartition r) (ht : ρ.Transitive) :
    (ρ.onBlocks r hm.invariant).Primitive := by
  refine ⟨ht.onBlocks hm.invariant, hm.nontrivial, ?_⟩
  intro s hs
  let t := Setoid.comap (Quotient.mk r) s
  have hinv : ρ.Invariant t := fun _ _ h g => hs h g
  have hle : r ≤ t := by
    intro x y hxy
    change s (Quotient.mk r x) (Quotient.mk r y)
    rw [Quotient.sound hxy]
  by_cases htop : t = ⊤
  · apply Or.inr
    apply Setoid.eq_top_iff.mpr
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ x y => exact Setoid.eq_top_iff.mp htop x y
  · apply Or.inl
    apply bot_unique
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ x y =>
      intro hab
      exact Quotient.sound (hm.maximal t hinv htop hle hab)

theorem MaximalPartition.card [Finite X] (hm : ρ.MaximalPartition r) :
    2 ≤ Nat.card (Quotient r) ∧ Nat.card (Quotient r) ≤ Nat.card X := by
  have := hm.nontrivial
  exact ⟨Finite.one_lt_card, Nat.card_le_card_of_surjective (Quotient.mk r)
    Quotient.mk_surjective⟩

/-- A transporter of two blocks restricts to a bijection of their fibers. -/
def fiberEquiv (hr : ρ.Invariant r) (a b : Quotient r) (g : G)
    (hg : (ρ.onBlocks r hr).act a g = b) :
    {x // Quotient.mk r x = a} ≃ {x // Quotient.mk r x = b} :=
  (ρ.actEquiv g).subtypeEquiv fun x => by
    rw [← hg]
    exact ((ρ.onBlocks r hr).actEquiv g).injective.eq_iff.symm

theorem Transitive.equal_blocks (ht : ρ.Transitive) (hr : ρ.Invariant r) (a b : Quotient r) :
    Nat.card {x // Quotient.mk r x = a} = Nat.card {x // Quotient.mk r x = b} := by
  obtain ⟨g, hg⟩ := ht.onBlocks hr a b
  exact Nat.card_congr (fiberEquiv hr a b g hg)

/-- Image permutations are the quotient generators and the original list
supplies their lifts. -/
theorem block_generators (hr : ρ.Invariant r) (s : List G) (hs : listGroup s = ⊤) :
    listGroup (s.map (ρ.onBlocks r hr).toPerm) = (ρ.onBlocks r hr).toPerm.range := by
  rw [listGroup_map, hs, MonoidHom.range_eq_map]

theorem block_kernel (hr : ρ.Invariant r) (g : G) :
    g ∈ (ρ.onBlocks r hr).toPerm.ker ↔ ∀ x, r (ρ.act x g) x := by
  rw [MonoidHom.mem_ker, ← inv_inj, inv_one, Equiv.Perm.ext_iff]
  constructor
  · intro h x
    have he := h (Quotient.mk r x)
    rw [inv_toPerm_apply, onBlocks_mk, Equiv.Perm.one_apply] at he
    exact Quotient.exact he
  · intro h a
    rw [inv_toPerm_apply, Equiv.Perm.one_apply]
    induction a using Quotient.inductionOn with
    | _ x => exact Quotient.sound (h x)

end GI.RightAction
