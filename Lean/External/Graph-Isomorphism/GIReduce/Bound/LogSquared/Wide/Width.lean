module

public import GIReduce.Bound.LogSquared.Wide.Internal

@[expose] public section

/-!
# Larger row sets at fixed section degree

D bounds the row count for the local projection algorithm. It never
replaces d in an intersection passed on to the recursive routine.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

theorem inherited {S K : Subgroup G} (h : GammaHat d K) (hS : S ≤ K) : GammaHat d S :=
  GammaHat.of_injective (Subgroup.inclusion hS) (Subgroup.inclusion_injective hS) h

variable (r : Short D)

structure Admissible (d : ℕ) : Prop where
  top : GammaHat d r.J.cover.denote
  base : GammaHat d r.B.group
  rows : ∃ W : Subgroup (Equiv.Perm (Fin r.q)), GammaHat d W ∧
    joint r.left r.right ≤ Star.outerGroup _ W

theorem original (x : Short d) : Admissible x d :=
  ⟨x.J.classBound,x.B.classBound,⊤,(GammaHat.perm (by simpa using x.short)).subgroup _,
    fun _ _ => Subgroup.mem_top _⟩

theorem of_cosets (hJ : GammaHat d r.J.cover.denote) (hB : GammaHat d r.B.group)
    (W : Subgroup (Equiv.Perm (Fin r.q))) (hw : GammaHat d W)
    (ha : Star.Inside W r.left) (hb : Star.Inside W r.right) : Admissible r d := by
  refine ⟨hJ,hB,W,hw,?_⟩
  rw [joint,listGroup_append,sup_le_iff,letters,letters,listGroup_cons_le,listGroup_cons_le]
  exact ⟨⟨ha.2,ha.1⟩,hb.2,hb.1⟩

variable (h : Admissible r d)
include h in
theorem first_class :
    GammaHat d (r.collapse.comp (joint r.left r.right).subtype).range := by
  obtain ⟨W,hw,hs⟩ := h.rows
  apply inherited (Star.outer_class W (Wreath.product_class h.top h.base) hw)
  rintro _ ⟨g,rfl⟩
  exact hs g.property

def first : Internal d :=
  internal r.left r.right r.collapse r.relations r.relations_spec r.left_full r.right_full
    r.numbered (first_class r h)

theorem first_compact : (first r h).Compact := compact _ _ _ _ _ _ _ _ _

theorem first_size : (first r h).measure ≤ r.measure^15 :=
  (length _ _ _ _ _ _ _ _ _).trans
    ((Nat.pow_le_pow_left r.source_le 5).trans_eq (pow_mul r.measure 3 5).symm)

theorem first_order :
    (first r h).logOrder ≤ r.q * (r.topLog + r.baseLog + r.q) := by
  apply Nat.clog_le_of_le_pow
  apply (order r.left r.right r.collapse r.relations r.relations_spec r.left_full
    r.right_full r.numbered (first_class r h)).trans
  rw [Short.Combined,Wreath.card,Nat.card_prod,Nat.card_fin,
    Nat.mul_comm r.q,pow_mul,pow_add,pow_add,mul_pow,mul_pow]
  have hj := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card r.J.cover.denote)
  have hb := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card r.B.group)
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hj _) (Nat.pow_le_pow_left hb _))
    ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

def read (z : (first r h).Reply) : r.Reply :=
  extract r.left r.right r.collapse r.relations r.relations_spec r.left_full r.right_full
    r.numbered (first_class r h) z

theorem read_good (z : (first r h).Reply) (hz : (first r h).Good z) :
    r.Good (read r h z) := by
  obtain ⟨hx,hl⟩ := extraction r.left r.right r.collapse r.relations r.relations_spec
    r.left_full r.right_full r.numbered (first_class r h) z hz
  refine ⟨hx,fun a ha => (hl a ha).trans ?_⟩
  have hu := Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans r.source_le) 2
  rw [← pow_mul] at hu
  exact hu.trans (Nat.pow_le_pow_right (by have := r.min_measure; omega) (by decide))

end GI.LogSquared.Wide
