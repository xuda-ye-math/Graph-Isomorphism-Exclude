module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Wreath
public import GITheory.Vector.Source.Atoms.Bounds

@[expose] public section

/-!
# A mixed layout for retained letters and the remaining slots

A separate color for each retained atom records exactly its alternating
group. Small slots of one kind share a local group. Projecting to one
letter color and forgetting letters are both explicit operations.
-/

namespace GI.Vector.Coordinates

open GI.Position.Batches.Mixed Equiv

structure Table (G S τ : Type) [Group G] {β : Type} (B : β → Type)
    [∀ b, Fintype (B b)] where
  kind : S → τ
  groups : τ → Subgroup G
  large : ∀ b, 5 ≤ Fintype.card (B b)

namespace Table

variable {G S τ β : Type} [Group G] [Fintype S] [DecidableEq S] [DecidableEq τ]
    [Fintype β] [DecidableEq β] {B : β → Type} [∀ b, Fintype (B b)]
    [∀ b, DecidableEq (B b)] (L : Table G S τ B)

def color : S ⊕ (Σ b, B b) → τ ⊕ β := Sum.map L.kind Sigma.fst

def layout : Layout G (S ⊕ (Σ b, B b)) (τ ⊕ β) where
  color := L.color
  letter := Sum.elim (fun _ => false) (fun _ => true)
  locals := Sum.elim L.groups (fun _ => ⊥)
  trivial i hi := by cases i with
    | inl => contradiction
    | inr => rfl
  large i hi := by
    cases i with
    | inl => contradiction
    | inr b =>
      let f : B b → {x : S ⊕ (Σ j, B j) // x ∈ Finset.univ.filter
          fun y => L.color y = .inr b} :=
        fun x => ⟨.inr ⟨b,x⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
      have hf : Function.Injective f := by
        intro x y he
        exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg Subtype.val he))).2
      have h := Fintype.card_le_of_injective f hf
      rw [Fintype.card_coe] at h
      exact (L.large b).trans h

def slotEquiv : L.layout.LocalRow ≃ S where
  toFun x := by
    rcases x with ⟨s | b,h⟩
    · exact s
    · exact (h rfl).elim
  invFun s := ⟨.inl s,by intro h; contradiction⟩
  left_inv x := by
    rcases x with ⟨s | b,h⟩
    · rfl
    · exact (h rfl).elim
  right_inv _ := rfl

def letterEquiv : L.layout.LetterRow ≃ Σ b, B b where
  toFun x := by
    rcases x with ⟨s | b,h⟩
    · contradiction
    · exact b
  invFun b := ⟨.inr b,rfl⟩
  left_inv x := by
    rcases x with ⟨s | b,h⟩
    · contradiction
    · rfl
  right_inv _ := rfl

def atomEquiv (b : β) : B b ≃ L.layout.fiber (.inr b) where
  toFun x := ⟨.inr ⟨b,x⟩,(L.layout.mem_fiber _ _).mpr rfl⟩
  invFun x := by
    rcases x with ⟨s | ⟨c,y⟩,hy⟩
    · have he := (L.layout.mem_fiber _ _).mp hy
      contradiction
    · have he : c = b := Sum.inr.inj ((L.layout.mem_fiber _ _).mp hy)
      exact he ▸ y
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨s | ⟨c,y⟩,hy⟩
    · have he := (L.layout.mem_fiber _ _).mp hy
      contradiction
    · have he : c = b := Sum.inr.inj ((L.layout.mem_fiber _ _).mp hy)
      subst c
      rfl

def restrict (b : β) : L.layout.ambient →* alternatingGroup (L.layout.fiber (.inr b)) :=
  (restrictPerm ((Wreath.projection G _).comp L.layout.action) (L.layout.fiber (.inr b))
    (fun g => L.layout.stable_fiber (L.layout.color_eq g) _)).codRestrict _ (fun g => by
      rw [Perm.mem_alternatingGroup,← Perm.sign_ofSubtype]
      exact L.layout.letter_sign g (.inr b) rfl)

def projection (b : β) : L.layout.ambient →* alternatingGroup (B b) :=
  (L.atomEquiv b).symm.altCongrHom.toMonoidHom.comp (L.restrict b)

theorem projection_one {g : L.layout.ambient} (hg : L.layout.LocalOnly g) (b : β) :
    L.projection b g = 1 := by
  have h : L.restrict b g = 1 := by
    refine Subtype.ext (Perm.ext fun x => Subtype.ext (hg _ ?_))
    rw [(L.layout.mem_fiber _ _).mp x.property]
    rfl
  rw [projection,MonoidHom.comp_apply,h,map_one]

def assignment {I : Type} (T : I → Type) [∀ i, Group (T i)] (s : S ↪ I)
    (h : ∀ x, IsSection (MulAut (T (s x))) (L.groups (L.kind x))) :
    L.layout.Assignment T where
  slot := L.slotEquiv.toEmbedding.trans s
  source x := by
    rcases x with ⟨u | b,hx⟩
    · exact h u
    · exact (hx rfl).elim

omit [DecidableEq S] [∀ b, DecidableEq (B b)] in
theorem sizes {t : ℕ} (h : ∀ x, Nat.card (L.groups (L.kind x)) ≤ 2 ^ t)
    (x : S ⊕ (Σ b, B b)) : Nat.card (L.layout.locals (L.layout.color x)) ≤ 2 ^ t := by
  cases x with
  | inl u => exact h u
  | inr =>
    change Nat.card (⊥ : Subgroup G) ≤ 2 ^ t
    rw [Subgroup.card_bot]
    exact Nat.one_le_pow _ _ (by decide)

end Table
end GI.Vector.Coordinates
