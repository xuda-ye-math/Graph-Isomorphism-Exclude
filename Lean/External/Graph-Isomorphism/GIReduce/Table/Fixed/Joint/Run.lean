module

public import GIReduce.Table.Fixed.Joint.Layer

@[expose] public section

/-!
# A table algorithm on the joint image

The extension acts on the original rows through its first projection.
A separate action supplies the labels. The joint image retains both.
The local presentation used to price its elementary operations includes
the base and label generators and has no additional input rows. All
actual cells are passed directly, after taking full preimages.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful GI.Tables.Label

variable {G H P : Type} [Group G] [Group H] [Group P] {d s k : ℕ}
    {R : Numbered d s G} {E : Extension d H P} {τ : RightAction H (Fin k)} {i : Fin k}

structure Labelling (E : Extension d H P) (τ : RightAction H (Fin k)) (i : Fin k) where
  n : ℕ
  points : RightAction P (Fin n)
  m : ℕ
  parents : RightAction P (Fin m)
  layer : Layer points parents
  active : Finset (Fin n)
  width : ℕ
  labels : Restriction (τ.comap E.first) i layer active d width

def presentation (G : Type) [Group G] : Tables.Input G where
  rows := 0
  action := ⟨fun x _ => x,fun _ => rfl,fun _ _ _ => rfl⟩
  cell := fun i => Fin.elim0 i
  compatible := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

namespace Labelling

variable (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (z : Labelling E τ i)

abbrev extra := E.labels z.points

abbrev localInput := presentation (G × z.extra.group)

abbrev projection := E.projection z.points S

abbrev scope := E.scope z.points S

def basis :=
  Label.Orbit.basis (z.scope S) (internal r) (z.localInput (G := G)) z.n k *
    allowance z.m z.width

variable (h : Fits R z.extra r t) (a : Cells H k)

def inner : Cmd (addAuxiliary R z.extra) (internal r) z.localInput (Answer (E.joint z.points)) :=
  (E.restriction z.labels).solve (z.scope S) (internal r) z.localInput hd ((z.projection S).cells a)

def units (s k n : ℕ) := (k + 1) ^ 2 * (s + n + 1) ^ 4

def solve : Cmd R r t (Answer H) :=
  .charge (units s k z.n * t.measure R ^ r.operation)
    ((relay R z.extra r t z.localInput h (z.inner S r hd a)).bind fun b =>
      .done ((z.projection S).descend b))

variable (f : Replies R r t)

theorem solve_exact (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries a))
    (hv : Valid f (z.solve S r t hd h a)) :
    Exact ((z.solve S r t hd h a).run f) (Matches τ (entries a)) := by
  rw [Valid,solve,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at hv
  rw [solve,Query.run,Query.run_bind,Query.run,relay_run]
  apply (z.projection S).descend_exact τ a
  exact (E.restriction z.labels).solve_exact (z.scope S) (internal r) z.localInput hd
    _ _ ((z.projection S).transitive τ i ht) ((z.projection S).compatible τ a hc)
    (relay_valid R z.extra r t z.localInput h _ f hv)

end Labelling

end GI.Tables.Fixed.Joint
