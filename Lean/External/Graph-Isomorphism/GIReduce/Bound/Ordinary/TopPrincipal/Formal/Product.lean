module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Transitions
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Roster

@[expose] public section

/-!
# Placing different local groups in a common group

Embed each group in just its own product coordinate. Lists and local
actions are transported along this explicit isomorphism. A single
identity element suffices for the local list at each letter.
-/

namespace GI.Vector.Coordinates

open GI.Position.Batches.Mixed GI.Vector.Affine.Frame.Coordinate

namespace LocalProduct

variable {τ : Type} [DecidableEq τ] (H : τ → Type) [∀ j, Group (H j)]

def insert (j : τ) : H j →* (∀ k, H k) where
  toFun a k := if e : j = k then e ▸ a else 1
  map_one' := by
    funext k
    by_cases e : j = k
    · subst k
      exact dite_eq_left rfl
    exact dite_eq_right e
  map_mul' a b := by
    funext k
    by_cases e : j = k
    · subst k
      rw [Pi.mul_apply,dite_eq_left rfl,dite_eq_left rfl,dite_eq_left rfl]
    rw [Pi.mul_apply,dite_eq_right e,dite_eq_right e,dite_eq_right e,one_mul]

def groups (j : τ) : Subgroup (∀ k, H k) := (insert H j).range

theorem extract (j : τ) (a : H j) : insert H j a j = a := dite_eq_left rfl

def iso (j : τ) : H j ≃* groups H j where
  toFun a := (insert H j).rangeRestrict a
  invFun b := b.val j
  left_inv a := extract H j a
  right_inv b := by
    obtain ⟨a,ha⟩ := b.property
    apply Subtype.ext
    change insert H j (b.val j) = b.val
    rw [← ha,extract]
  map_mul' := map_mul _

theorem liftSection (j : τ) {T : Type} [Group T] (h : IsSection T (H j)) :
    IsSection T (groups H j) :=
  h.trans (IsSection.of_surjective (iso H j).toMonoidHom (iso H j).surjective)

def localList (s : ∀ j, List (H j)) (j : τ) : List (groups H j) :=
  (s j).map (iso H j)

theorem localList_full (s : ∀ j, List (H j)) (hs : ∀ j a, a ∈ s j) (j : τ) (a : groups H j) :
    a ∈ localList H s j := by
  obtain ⟨b,rfl⟩ := (iso H j).surjective a
  exact List.mem_map.mpr ⟨b,hs j b,rfl⟩

theorem size (j : τ) : Nat.card (groups H j) = Nat.card (H j) :=
  Nat.card_congr (iso H j).symm.toEquiv

noncomputable def action {F : Type} [Field F] {U : τ → Type}
    [∀ j, AddCommGroup (U j)] [∀ j, Module F (U j)] (R : ∀ j, Normalized F (H j) (U j))
    (j : τ) : Normalized F (groups H j) (U j) :=
  (R j).comap (iso H j).symm.toMonoidHom

end LocalProduct

namespace Table

variable {G S τ β : Type} [Group G] [Fintype S] [DecidableEq S] [DecidableEq τ]
    [Fintype β] [DecidableEq β] {B : β → Type} [∀ b, Fintype (B b)]
    [∀ b, DecidableEq (B b)] (L : Table G S τ B)

def rosterAt (s : ∀ j, List (L.groups j)) :
    ∀ x, List (L.layout.locals (L.layout.color x))
  | .inl x => s (L.kind x)
  | .inr _ => [1]

omit [DecidableEq S] [∀ b, DecidableEq (B b)] in
theorem rosterAt_full (s : ∀ j, List (L.groups j)) (hs : ∀ j a, a ∈ s j) :
    ∀ x a, a ∈ L.rosterAt s x
  | .inl x, a => hs (L.kind x) a
  | .inr _, a => by
      change a ∈ [1]
      rw [List.mem_singleton]
      exact Subtype.ext (Subgroup.mem_bot.mp a.property)

def roster [DecidableEq G] (t : ℕ) (positions : List (S ⊕ (Σ b, B b)))
    (hp : ∀ x, x ∈ positions) (hn : positions.Nodup)
    (s : ∀ j, List (L.groups j)) (hs : ∀ j a, a ∈ s j)
    (ht : ∀ x, Nat.card (L.groups (L.kind x)) ≤ 2 ^ t) :
    Chart.Action.RosterData L.layout t :=
  Chart.Action.RosterData.build L.layout t positions hp hn (L.rosterAt s)
    (L.rosterAt_full s hs) (L.sizes ht)

def Space (F : Type) (U : τ → Type) : τ ⊕ β → Type
  | .inl j => U j
  | .inr _ => F

instance spaceAdd {F : Type} [Field F] {U : τ → Type} [∀ j, AddCommGroup (U j)] :
    ∀ j : τ ⊕ β, AddCommGroup (Space F U j)
  | .inl j => inferInstanceAs (AddCommGroup (U j))
  | .inr _ => inferInstanceAs (AddCommGroup F)

instance spaceModule {F : Type} [Field F] {U : τ → Type} [∀ j, AddCommGroup (U j)]
    [∀ j, Module F (U j)] : ∀ j : τ ⊕ β, Module F (Space F U j)
  | .inl j => inferInstanceAs (Module F (U j))
  | .inr _ => inferInstanceAs (Module F F)

noncomputable def actions {F : Type} [Field F] {U : τ → Type} [∀ j, AddCommGroup (U j)]
    [∀ j, Module F (U j)] (R : ∀ j, Normalized F (L.groups j) (U j)) :
    ∀ i, Normalized F (L.layout.locals i) (Space F U i)
  | .inl j => R j
  | .inr _ => Normalized.trivial _ _ _

end Table
end GI.Vector.Coordinates
