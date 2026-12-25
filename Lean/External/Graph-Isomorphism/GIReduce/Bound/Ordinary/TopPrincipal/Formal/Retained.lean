module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Atoms
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Product
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Extension
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.BranchGens

@[expose] public section

/-!
# Reading retained alternating groups from the mixed layout

One color records each large atom, even if several such atoms belong
to a single slot. The letter count, actual image and the action of the
whole tuple of alternating groups use the same explicit projections.
-/

namespace GI.Vector.Source.Atoms

open GI.Vector.Coordinates Equiv

variable {Z S τ G H : Type} [Group G] [Group H] {Ω : Z → Type}
    [∀ z, DecidableEq (Ω z)] [∀ z, Fintype (Ω z)] (B : ∀ z, Fin 4 → Finset (Ω z))

abbrev Key := Σ z, Large (B z)
abbrev LetterType (b : Key B) := Atom (B b.1) b.2.val

def mixed (kind : S → τ) (groups : τ → Subgroup G) : Coordinates.Table G S τ (LetterType B) where
  kind := kind
  groups := groups
  large b := b.2.property

variable [Fintype S] [DecidableEq S] [DecidableEq τ] [Fintype Z] [DecidableEq Z]
    (L : Coordinates.Table G S τ (LetterType B))

def lettersEquiv : L.layout.LetterRow ≃ Σ z, RetainedLetters (B z) :=
  L.letterEquiv.trans (sigmaAssoc (fun z (c : Large (B z)) => Atom (B z) c.val))

omit [DecidableEq S] in
theorem mixed_letters {h : Z → ℕ} {m : ℕ}
    (hb : ∀ z i, 2 ^ (B z i).card ≤ h z ^ 32) (hm : ∏ z, h z ≤ m) :
    2 ^ Fintype.card L.layout.LetterRow ≤ m ^ 128 := by
  rw [Fintype.card_congr (lettersEquiv B L)]
  exact total_retained B hb hm

instance retainedDec : DecidableEq (Σ b, LetterType B b) := inferInstance

def readProduct : L.layout.ambient →* ∀ z, Product (B z) :=
  MonoidHom.pi fun z => MonoidHom.pi fun c => L.projection ⟨z,c⟩

theorem readProduct_one {g : L.layout.ambient} (hg : L.layout.LocalOnly g) :
    readProduct B L g = 1 :=
  funext fun z => funext fun c => L.projection_one hg ⟨z,c⟩

variable (J : ∀ z, Subgroup (Perm (Ω z))) (f : H →* Perm Z)
    (u : ∀ z, f.ker →* formal (B z) (J z))
    (hJ : ∀ z, alternatingGroup (Ω z) ≤ J z)

def atomAction (b : Key B) : branch B J f u →* alternatingGroup (LetterType B b) where
  toFun a := branchProduct B J f u hJ a b.1 b.2
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

def mixedMap (D : L.Shift H) : branch B J f u →* L.layout.ambient :=
  (D.restrict (branch B J f u).subtype).actual (atomAction B J f u hJ)

theorem read_actual (D : L.Shift H) (g : branch B J f u) :
    readProduct B L (mixedMap B L J f u hJ D g) = branchProduct B J f u hJ g :=
  funext fun z => funext fun c =>
    (D.restrict (branch B J f u).subtype).projection_actual (atomAction B J f u hJ) g ⟨z,c⟩

noncomputable section

variable {F I : Type} [Field F] {V : τ → Type} [∀ j, AddCommGroup (V j)]
    [∀ j, Module F (V j)] {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (R : ∀ j, Normalized F (L.groups j) (V j))
    (small : I → Prop) [DecidablePred small] (idSlot : Subtype small ≃ S)
    (E : ∀ x : Subtype small, W x.val ≃ₗ[F] V (L.kind (idSlot x)))
    (Q : ∀ x, ¬small x → Normalized F (∀ z, Product (B z)) (W x))

def mixedSlots : Slots F L.layout W where
  U := Coordinates.Table.Space F V
  localAction := L.actions R
  small := small
  rows := idSlot.trans L.slotEquiv.symm
  frame := E
  pinned x hx := (Q x hx).comap (readProduct B L)
  fixes g hg x hx v := by
    change (Q x hx).act (readProduct B L g) v = _
    rw [readProduct_one B L hg,(Q x hx).one]

theorem pinned_actual (D : L.Shift H) (g : branch B J f u)
    (x : I) (hx : ¬small x) (v : W x) :
    ((mixedSlots B L R small idSlot E Q).pinned x hx).act (mixedMap B L J f u hJ D g) v =
      (Q x hx).act (branchProduct B J f u hJ g) v := by
  change (Q x hx).act (readProduct B L (mixedMap B L J f u hJ D g)) v = _
  rw [read_actual]

end
end GI.Vector.Source.Atoms
