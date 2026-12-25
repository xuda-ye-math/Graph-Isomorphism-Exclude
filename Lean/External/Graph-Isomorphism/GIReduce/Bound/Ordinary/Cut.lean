module

public import GIReduce.Bound.Ordinary.Trivial

@[expose] public section

/-!
# The terminal-block ordinary task

The top domain consists of the block indices. The original permutation
domain carries the local parts, including any blocks whose local group
is trivial. Both the top and largest local factor satisfy a square-root
bound on their rounded logarithms.
-/

namespace GI.Faithful.Terminal

open GI.Bound GI.Faithful.Ordinary

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p)

def isolateLift (a : Fin t.m) (k : t.Base) : t.Base :=
  ⟨t.focus a k,t.part_le a ⟨k,rfl⟩⟩

theorem isolateLift_same (a : Fin t.m) (k : t.Base) :
    t.focus a (t.isolateLift a k) = t.focus a k := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rw [t.focus_apply,isolateLift,t.focus_apply]
  split <;> rfl

theorem isolateLift_other (a b : Fin t.m) (hab : a ≠ b) (k : t.Base) :
    t.focus b (t.isolateLift a k) = 1 := by
  apply t.focus_pointwise
  intro i hi
  change (t.focus a k).val i = i
  rw [t.focus_apply,ite_eq_right (hi ▸ Ne.symm hab)]

theorem focus_one (k : t.Base) : (∀ a, t.focus a k = 1) ↔ k.val = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have he := congrArg (fun e : t.extended => e.val i) (h (t.cell i))
    change (t.focus (t.cell i) k).val i = _ at he
    rwa [t.focus_apply,ite_eq_left rfl] at he
  · intro hk a
    have h : k = 1 := Subtype.ext hk
    rw [h,map_one]

def projection : t.extended →* t.promote.cover.denote := t.promote.cover.project

theorem inj : Function.Injective t.projection := t.promote.projection_injective

def component (a : Fin t.m) : t.Base →* t.promote.cover.denote :=
  t.projection.comp (t.focus a)

theorem separated (k : t.Base) :
    (∀ a, t.component a k = 1) ↔ t.projection k.val = 1 := by
  simp only [component, MonoidHom.comp_apply, ← map_one t.projection, t.inj.eq_iff]
  exact t.focus_one k

theorem transported (g : t.extended) (k l : t.Base) (hl : l.val = g * k.val * g⁻¹)
    (a : Fin t.m) : t.component (t.topMap g a) l =
      t.projection g * t.component a k * (t.projection g)⁻¹ := by
  have he : l = MulAut.conjNormal g k := Subtype.ext hl
  subst l
  simp only [component, MonoidHom.comp_apply,t.conjugate_focus,map_mul,map_inv]

def frame : Frame t.promote.toInternal where
  kernel := t.Base
  normal := (inferInstance : t.Base.Normal)
  full := bot_le
  generators := t.shorten t.allGens
  generated := (t.shorten_eq _).trans t.all_generated
  short := (t.shorten_length _).trans (Nat.pow_le_pow_left t.promote.degree_le_measure 2)
  degree := t.m
  degree_le := t.length
  top := t.topMap
  via := le_rfl
  m := t.m
  count := t.length.trans (Nat.le_succ _)
  owner := t.cell
  slots := t.topMap
  equivariant g y := (t.topMap_apply g y).symm
  trivial := le_rfl
  factor := t.component
  lift := t.isolateLift
  value _ _ := rfl
  same a k := congrArg t.promote.cover.project (t.isolateLift_same a k)
  different := by
    intro a b hab k
    exact (congrArg t.projection (t.isolateLift_other a b hab k)).trans (map_one t.projection)
  separate := t.separated
  conjugate := t.transported
  pointwise := by
    intro a k h
    exact (congrArg t.projection (t.focus_pointwise a k h)).trans (map_one t.projection)

theorem frame_top : (t.frame.topLog + 1)^2 ≤
    x.degree * (p.eval (Scales.mk d).P (logSize x.degree + 1))^2 := t.extended_top

theorem frame_local (a : Fin t.frame.m) :
    t.frame.localLog a = Nat.clog 2 (Nat.card (t.Part a)) := by
  change Nat.clog 2 (Nat.card (t.projection.comp (t.focus a)).range) = _
  rw [MonoidHom.range_comp]
  exact congrArg (Nat.clog 2) (Nat.card_congr
    ((t.Part a).equivMapOfInjective _ t.inj).toEquiv).symm

theorem frame_max (hs : 1 ≤ x.degree) :
    (t.frame.maxLog+1)^2 ≤ x.degree * (logSize x.degree + 1)^2 := by
  have hm : Nonempty (Fin t.frame.m) := ⟨t.cell ⟨0,hs⟩⟩
  obtain ⟨a,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty t.frame.localLog
  rw [Frame.maxLog,he,t.frame_local]
  exact t.local_bound a

end GI.Faithful.Terminal
