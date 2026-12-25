module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Probe

@[expose] public section

/-!
# Compact controls at a screened stage

The current subgroup fixes the root label. The additional mark
makes the chosen second label stationary as well. Linkage then
extends pointwise fixation of the two rows to the entire part.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} (t : Input d m s k n G Q)

structure Marked (l a : ℕ) (B : Type) where
  fit : MovingRows.Fit t.numbered a B
  mark : t.Mark l
  probe : ∀ i, mark.expanded.Probe (mark.index i) a B

namespace MovingRows

open GI.Faithful.Ordinary

variable {t} (C : t.MovingRows a) (A : Parts t.S.rows (Fin l))
    (i : Fin k) (u : ℕ) (b : Fin n → Bool) (z : GeneratorCoset (t.S.isotropy i))
    (hp : GammaHat d t.S.points.toPerm.range) (p : Fin l)

def mark : (t.stageProblem A i u b z hp).Mark k where
  action := t.S.rows.comap (t.S.forgetRoot i (t.groupAt i z))
  sample := CompactRows.sample A i u

abbrev pairGroup :=
  (mark A i u b z hp).expanded.S.isotropy ((mark A i u b z hp).index p)

def first : pairGroup A i u b z hp p →* t.S.isotropy i :=
  (t.groupAt i z).subtype.comp (pairGroup A i u b z hp p).subtype

def second : pairGroup A i u b z hp p →* t.S.isotropy (CompactRows.sample A i u p) :=
  ((t.S.inclusion i (t.groupAt i z)).comp (pairGroup A i u b z hp p).subtype).codRestrict _
    (fun g => (mark A i u b z hp).fixes_mark p g)

def oldTop : pairGroup A i u b z hp p →* Q :=
  (original i z).comp (pairGroup A i u b z hp p).subtype

variable (L : Linkage (S := t.S) A t.source) (hz : t.screen A i u z = true)

def marked : (t.stageProblem A i u b z hp).Marked k a Q where
  fit := C.tagFit i z hp
  mark := mark A i u b z hp
  probe p := {
    bounded := (C.classBound.subgroup _).subgroup _
    b := s
    r := C.degree i + C.degree (CompactRows.sample A i u p)
    base := Nat.le_add_right _ _
    size := by have := C.size i; have := C.size (CompactRows.sample A i u p); omega
    small := by have := C.small i; have := C.small (CompactRows.sample A i u p); omega
    ordinary := t.numbered.action.comp (oldTop A i u b z hp p)
    localAction := pair ((C.action i).comp (first A i u b z hp p))
      ((C.action _).comp (second A i u b z hp p))
    bound := image_bound t.numbered _
    fixes := by
      intro g ho hr
      rw [MonoidHom.comp_apply,← map_one t.numbered.action,t.numbered.injective.eq_iff] at ho
      obtain ⟨h₁,h₂⟩ := (pair_ker _ _ _).mp hr
      rw [Mark.fiber]
      exact C.two_rows i z A u p L hz g.val ho h₁
        ((mark A i u b z hp).fixes_mark p g) h₂ }

end MovingRows
end GI.Faithful.Linked.Input
