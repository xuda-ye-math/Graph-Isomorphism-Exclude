module

public import GIReduce.Bound.Ordinary.Enlarge.Ambient
public import GIReduce.Bound.Ordinary.Table.Local.Split

@[expose] public section

/-!
# Compact row actions when the initial top is trivial

A binary relation on n² ordered pairs is controlled by the two
actions on n letters. Restrict both to an invariant row and use
the disjoint union. The number of letters is linear in row size.
No representatives of permutation images are selected here.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (t : Input d m s k n G Q)

structure CompactRows (a : ℕ) where
  trivial : ∀ g, t.S.top g = 1
  classBound : GammaHat d G
  degree : Fin k → ℕ
  small : ∀ i, degree i ≤ 2*a
  size : ∀ i, degree i ≤ 2*n
  action : ∀ i, G →* Perm (degree i)
  silent : ∀ i g, action i g = 1 ↔ ∀ y ∈ t.S.fiber i, t.S.points.act y g = y

end GI.Faithful.Linked.Input

namespace GI.Faithful.Linked.Paired

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)

def letters (i : Fin k) := Finset.univ.filter (fun y => x.incidence i y = true)

theorem letters_iff (i : Fin k) (y : Fin n) : y ∈ x.letters i ↔ y ∈ x.B.fiber i := by
  simp only [letters,Finset.mem_filter,Finset.mem_univ,true_and,x.incidence_eq]

theorem letters_size (i : Fin k) : (x.letters i).card = Nat.card (x.B.fiber i) := by
  have h : (x.letters i : Set (Fin n)) = x.B.fiber i := Set.ext (x.letters_iff i)
  rw [← h]
  change _ = Nat.card (x.letters i)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem letters_le (i : Fin k) : (x.letters i).card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

variable (ht : ∀ g, x.B.top g = 1) (i : Fin k) (r : Fin 2)

include ht in
theorem stays (y : x.letters i) (g : G) :
    (x.B.side r).act y.val g ∈ x.letters i := by
  rw [x.letters_iff]
  have h := x.B.moves r g i y.val ((x.letters_iff i _).mp y.property)
  rwa [ht,RightAction.act_one] at h

def restricted : RightAction G (x.letters i) where
  act y g := ⟨(x.B.side r).act y.val g,x.stays ht i r y g⟩
  act_one _ := Subtype.ext (RightAction.act_one _ _)
  act_mul _ _ _ := Subtype.ext (RightAction.act_mul _ _ _ _)

def alphabet := ((x.letters i).orderIsoOfFin rfl).toEquiv.symm

def compactSide : G →* Perm (x.letters i).card :=
  (x.alphabet i).permCongrHom.toMonoidHom.comp (x.restricted ht i r).toPerm

theorem compactSide_ker (g : G) :
    x.compactSide ht i r g = 1 ↔ ∀ y ∈ x.B.fiber i, (x.B.side r).act y g = y := by
  change (x.alphabet i).permCongrHom ((x.restricted ht i r).toPerm g) = 1 ↔ _
  rw [← map_one (x.alphabet i).permCongrHom,(x.alphabet i).permCongrHom.injective.eq_iff,
    ← MonoidHom.mem_ker,RightAction.ker_iff_fixed]
  exact ⟨fun h y hy => congrArg Subtype.val (h ⟨y,(x.letters_iff i _).mpr hy⟩),
    fun h y => Subtype.ext (h y.val ((x.letters_iff i _).mp y.property))⟩

def compactPair :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp
      ((x.compactSide ht i 0).prod (x.compactSide ht i 1)))

theorem compactPair_ker (g : G) :
    x.compactPair ht i g = 1 ↔ ∀ y ∈ x.B.square.fiber i, x.B.square.points.act y g = y := by
  rw [x.B.fixed_iff,← x.compactSide_ker ht i 0 g,← x.compactSide_ker ht i 1 g]
  let f := (x.compactSide ht i 0).prod (x.compactSide ht i 1)
  let p := finSumFinEquiv.permCongrHom.toMonoidHom.comp
    (Equiv.Perm.sumCongrHom (Fin (x.letters i).card) (Fin (x.letters i).card))
  have hp : Function.Injective p :=
    finSumFinEquiv.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective
  change p (f g) = 1 ↔ _
  rw [← map_one p,hp.eq_iff]
  exact Prod.ext_iff

def compactRows (u v : Perm n) (h : GammaHat d G) (ha : ∀ j, Nat.card (x.B.fiber j) ≤ a) :
    (x.diagonal u v).CompactRows a where
  trivial := ht
  classBound := h
  degree i := (x.letters i).card + (x.letters i).card
  small i := by rw [← two_mul,x.letters_size]; exact Nat.mul_le_mul_left _ (ha i)
  size i := by
    rw [← two_mul]
    exact Nat.mul_le_mul_left _ ((x.letters_le i).trans (by
      rw [← sq]
      exact Nat.le_self_pow (by decide) _))
  action i := x.compactPair ht i
  silent i := x.compactPair_ker ht i

end GI.Faithful.Linked.Paired
