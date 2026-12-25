module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Law

@[expose] public section

/-!
# A bipartite system of native edge comparisons

A walk transports the single correction at its starting vertex.
Reversing a walk inverts this function. The product law keeps the
same vertex twists for every walk with the same endpoints.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

structure Network (F G I : Type) [Field F] [Group G] (C : I → Type)
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] where
  ρ : RightAction G I
  M : Motion F ρ C
  side : I → Bool
  fixed : ∀ i g, side (ρ.act i g) = side i
  adj : I → I → Prop
  flip : ∀ {i j}, adj i j → adj j i
  cross : ∀ {i j}, adj i j → side i ≠ side j
  shift : ∀ {i j}, adj i j → ∀ g, adj (ρ.act i g) (ρ.act j g)
  arc : ∀ {i j}, adj i j → Arc F G (C i) (C j)
  reverse : ∀ {i j} (e : adj i j), arc (flip e) = (arc e).symm
  one : ∀ {i j} (e : adj i j), (arc e).out false 1 (M.unit i) = M.unit j
  law : ∀ {i j} (e : adj i j) g,
    Law g (Step.fromMotion M (show ρ.act i g = _ from rfl))
      (Step.fromMotion M (show ρ.act j g = _ from rfl)) (arc e) (arc (shift e g))

namespace Network

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C) {i j k l : I} {g h : G}

def Satisfies (t : Bool) (g : G) (a : ∀ i, (C i)ˣ) :=
  ∀ ⦃i j⦄ (e : N.adj i j), (N.arc e).out t g (a i) = a j

def solutions (t : Bool) : Set G := {g | ∃ a, N.Satisfies t g a}

abbrev step (i : I) (g : G) :=
  Step.fromMotion N.M (show N.ρ.act i g = _ from rfl)

inductive Walk : I → I → Type where
  | nil (i : I) : Walk i i
  | push {i j k : I} (a : Walk i j) (e : N.adj j k) : Walk i k

namespace Walk

variable {N}

def length : ∀ {i j}, N.Walk i j → ℕ
  | _,_, .nil _ => 0
  | _,_, .push a _ => a.length + 1

def arc : ∀ {i j}, N.Walk i j → Arc F G (C i) (C j)
  | _,_, .nil _ => .refl _ _ _
  | _,_, .push a e => a.arc.trans (N.arc e)

def shift (g : G) : ∀ {i j}, N.Walk i j → N.Walk (N.ρ.act i g) (N.ρ.act j g)
  | _,_, .nil i => .nil _
  | _,_, .push a e => (a.shift g).push (N.shift e g)

def prepend (e : N.adj i j) : ∀ {k}, N.Walk j k → N.Walk i k
  | _, .nil _ => .push (.nil _) e
  | _, .push a t => (a.prepend e).push t

def reverse : ∀ {i j}, N.Walk i j → N.Walk j i
  | _,_, .nil i => .nil i
  | _,_, .push a e => a.reverse.prepend (N.flip e)

variable (a : N.Walk i j)

theorem shift_length (g : G) : (a.shift g).length = a.length := by
  induction a <;> simp_all only [shift,length]

theorem prepend_length (e : N.adj k i) : (a.prepend e).length = a.length + 1 := by
  induction a <;> simp_all only [prepend,length]

theorem reverse_length : a.reverse.length = a.length := by
  induction a <;> simp_all only [reverse,length,prepend_length]

theorem prepend_arc (e : N.adj k i) : (a.prepend e).arc = (N.arc e).trans a.arc := by
  induction a <;> simp_all only [prepend,arc,Arc.refl_trans,Arc.trans_refl,Arc.trans_assoc]

theorem reverse_arc : a.reverse.arc = a.arc.symm := by
  induction a with
  | nil =>
    rw [reverse,arc]
    ext1
    · rfl
    simp [Arc.refl,Arc.symm,Arc.out,Arc.unitMap]
  | push b e ih =>
    rw [reverse,prepend_arc,N.reverse,ih,arc]
    ext1
    · rfl
    rename_i t g
    apply ((b.arc.trans (N.arc e)).out_bijective t g).injective
    rw [Arc.out_symm]
    simp

theorem one : a.arc.out false 1 (N.M.unit i) = N.M.unit j := by
  induction a <;> simp_all only [arc,Arc.refl_out,Arc.trans_out,N.one]

theorem law (g : G) : Law g (N.step i g) (N.step j g) a.arc (a.shift g).arc := by
  induction a with
  | nil => rw [shift,arc,arc]; exact Law.refl _ _
  | push _ e ih => rw [shift,arc,arc]; exact ih.trans (N.law e g)

theorem pass {t : Bool} {v : ∀ i, (C i)ˣ} (h : N.Satisfies t g v) :
    a.arc.out t g (v i) = v j := by
  induction a with
  | nil => rw [arc,Arc.refl_out]
  | push b e ih => rw [arc,Arc.trans_out,ih,h e]

end Walk

end Network

end GI.Auxiliary.SingleExponential.Operators.Paths
