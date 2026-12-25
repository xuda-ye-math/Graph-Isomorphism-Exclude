module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Options

@[expose] public section

/-!
# Actions of row stabilizers on the two letter sets

A row can move under the enlarged group. Its stabilizer acts on the
two copies of its actual letters, and the kernel is exactly the
pointwise stabilizer of the corresponding square.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (t : Input d m s k n G Q)

structure MovingRows (a : ℕ) where
  classBound : GammaHat d G
  degree : Fin k → ℕ
  small : ∀ i, degree i ≤ 2*a
  size : ∀ i, degree i ≤ 2*n
  action : ∀ i, t.S.isotropy i →* Perm (degree i)
  silent : ∀ i g, action i g = 1 ↔ ∀ y ∈ t.S.fiber i, t.S.points.act y g.val = y

end GI.Faithful.Linked.Input

namespace GI.Faithful.Linked.Paired

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)

variable (i : Fin k) (r : Fin 2)

theorem fixesLetters (y : x.letters i) (g : x.B.square.isotropy i) :
    (x.B.side r).act y.val g.val ∈ x.letters i := by
  rw [x.letters_iff]
  have h := x.B.moves r g.val i y.val ((x.letters_iff i _).mp y.property)
  have he : x.B.rows.act i (x.B.top g.val) = i := g.property
  rwa [he] at h

def letterAction : RightAction (x.B.square.isotropy i) (x.letters i) where
  act y g := ⟨(x.B.side r).act y.val g.val,x.fixesLetters i r y g⟩
  act_one _ := Subtype.ext (RightAction.act_one _ _)
  act_mul _ _ _ := Subtype.ext (RightAction.act_mul _ _ _ _)

def movingSide : x.B.square.isotropy i →* Perm (x.letters i).card :=
  (x.alphabet i).permCongrHom.toMonoidHom.comp (x.letterAction i r).toPerm

theorem movingSide_ker (g : x.B.square.isotropy i) :
    x.movingSide i r g = 1 ↔ ∀ y ∈ x.B.fiber i, (x.B.side r).act y g.val = y := by
  change (x.alphabet i).permCongrHom ((x.letterAction i r).toPerm g) = 1 ↔ _
  rw [← map_one (x.alphabet i).permCongrHom,(x.alphabet i).permCongrHom.injective.eq_iff,
    ← MonoidHom.mem_ker,RightAction.ker_iff_fixed]
  exact ⟨fun h y hy => congrArg Subtype.val (h ⟨y,(x.letters_iff i _).mpr hy⟩),
    fun h y => Subtype.ext (h y.val ((x.letters_iff i _).mp y.property))⟩

def movingPair :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp
      ((x.movingSide i 0).prod (x.movingSide i 1)))

theorem movingPair_ker (g : x.B.square.isotropy i) :
    x.movingPair i g = 1 ↔ ∀ y ∈ x.B.square.fiber i, x.B.square.points.act y g.val = y := by
  rw [x.B.fixed_iff,← x.movingSide_ker i 0 g,← x.movingSide_ker i 1 g]
  let f := (x.movingSide i 0).prod (x.movingSide i 1)
  let p := finSumFinEquiv.permCongrHom.toMonoidHom.comp
    (Equiv.Perm.sumCongrHom (Fin (x.letters i).card) (Fin (x.letters i).card))
  have hp : Function.Injective p :=
    finSumFinEquiv.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective
  change p (f g) = 1 ↔ _
  rw [← map_one p,hp.eq_iff]
  exact Prod.ext_iff

def movingRows (u v : Perm n) (h : GammaHat d G) (ha : ∀ j, Nat.card (x.B.fiber j) ≤ a) :
    (x.diagonal u v).MovingRows a where
  classBound := h
  degree i := (x.letters i).card + (x.letters i).card
  small i := by rw [← two_mul,x.letters_size]; exact Nat.mul_le_mul_left _ (ha i)
  size i := by
    rw [← two_mul]
    exact Nat.mul_le_mul_left _ ((x.letters_le i).trans (by
      rw [← sq]
      exact Nat.le_self_pow (by decide) _))
  action i := x.movingPair i
  silent i := x.movingPair_ker i

end GI.Faithful.Linked.Paired
