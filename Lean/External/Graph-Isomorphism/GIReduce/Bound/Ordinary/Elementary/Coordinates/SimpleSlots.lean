module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Optional

@[expose] public section

/-!
# Transporting each simple slot

An alternating slot uses its natural letter bijection, read from
the old slot into the destination. The laws with named source and
destination slots avoid any choice of basis for dependent transport.
All other slots use the identity quotient.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module

variable {F G X : Type} [Field F] [Group G] {V : X → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]

structure SimpleSlots (M : TensorMotion F V G) where
  positive : ∀ i, 0 < finrank F (V i)
  C : X → Prop
  [dec : DecidablePred C]
  stable : ∀ g i, C (M.π g i) ↔ C i
  slot : ∀ i, C i → Alternating.Slot F (V i)
  e : ∀ g i j, M.π g i = j → ∀ hi : C i, ∀ hj : C j, (slot j hj).Ω ≃ (slot i hi).Ω
  one : ∀ i hi h, e 1 i i h hi hi = Equiv.refl _
  mul : ∀ g h i j k hj hk he hi h₁ h₂,
    e (g*h) i k he hi h₂ = (e g j k hk h₁ h₂).trans (e h i j hj hi h₁)
  compat : ∀ g i hi, Alternating.Intertwines
    (slot (M.π g i) ((stable g i).mpr hi)).ρ (slot i hi).ρ
    (e g i _ rfl hi ((stable g i).mpr hi)) (M.lift g i)

attribute [instance] SimpleSlots.dec

namespace SimpleSlots

variable {M : TensorMotion F V G} (S : SimpleSlots M)

abbrev optional (i : X) := Optional.choose (S.slot i)

abbrev pieces (i : X) := (S.optional i).pieces

theorem size (i : X) : Fintype.card (S.pieces i).I ≤ finrank F (V i)^32 :=
  (S.optional i).count (S.positive i)

abbrev source (g : G) (i : X) (hi : S.C i) := (S.stable g i).mpr hi

def move (g : G) (i : X) (a : (S.pieces (M.π g i)).I) : (S.pieces i).I :=
  (S.optional i).decode.symm (fun hi =>
    (S.slot _ (S.source g i hi)).move (S.slot i hi) (S.compat g i hi)
      ((S.optional _).decode a (S.source g i hi)))

theorem move_read (g : G) (i : X) (hi : S.C i) (a : (S.pieces (M.π g i)).I) :
    (S.optional i).read hi (S.move g i a) =
      (S.slot _ (S.source g i hi)).move (S.slot i hi) (S.compat g i hi)
        ((S.optional _).read (S.source g i hi) a) := by
  simp only [move,Optional.read,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem move_data (g : G) (i j : X) (h : M.π g i = j) (hi : S.C i) (hj : S.C j)
    (v : Pieces.Label S.pieces) :
    ((S.optional i).read hi (S.move g i (v (M.π g i)))).val =
      ((S.optional j).read hj (v j)).val.map (S.e g i j h hi hj).toEmbedding := by
  subst j
  rw [S.move_read,Alternating.Slot.move_val]

theorem ext (i : X) {a b : (S.pieces i).I}
    (h : ∀ hi, ((S.optional i).read hi a).val = ((S.optional i).read hi b).val) :
    a = b :=
  (S.optional i).decode.injective (funext fun hi => Subtype.ext (h hi))

theorem move_one (i : X) (v : Pieces.Label S.pieces) :
    S.move 1 i (v (M.π 1 i)) = v i := by
  apply S.ext i
  intro hi
  have h : M.π 1 i = i := by rw [map_one]; rfl
  rw [S.move_data 1 i i h hi hi,S.one]
  simp

theorem move_mul (g h : G) (i : X) (v : Pieces.Label S.pieces) :
    S.move (g*h) i (v (M.π (g*h) i)) =
      S.move h i (S.move g (M.π h i) (v (M.π g (M.π h i)))) := by
  apply S.ext i
  intro hi
  have hj := S.source h i hi
  have hk := S.source g _ hj
  have he : M.π (g*h) i = M.π g (M.π h i) := by rw [map_mul]; rfl
  rw [S.move_data _ _ _ he hi hk,S.move_read,Alternating.Slot.move_val,
    S.move_read,Alternating.Slot.move_val,
    S.mul g h _ _ _ rfl rfl he hi hj hk,Finset.map_map]
  rfl

theorem carry (g : G) (i : X) (a : (S.pieces (M.π g i)).I) (v : V (M.π g i))
    (hv : (S.pieces _).q a v = 0) :
    (S.pieces i).q (S.move g i a) (M.lift g i v) = 0 := by
  by_cases hi : S.C i
  · have hj := S.source g i hi
    apply ((S.optional i).yes hi _ _).mpr
    change (S.slot i hi).pieces.q ((S.optional i).read hi (S.move g i a)) _ = 0
    rw [S.move_read]
    exact (S.slot _ hj).carry (S.slot i hi) (S.compat g i hi) _ _
      (((S.optional _).yes hj _ _).mp hv)
  have hj : ¬S.C (M.π g i) := mt (S.stable g i).mp hi
  have h0 := ((S.optional _).no hj _ _).mp hv
  exact ((S.optional i).no hi _ _).mpr (by rw [h0,map_zero])

end SimpleSlots
end GI.Vector.Coordinates
