module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.History
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Cursor
public import Isomorphism.First.Quartic.First.Linear.Engine.Space

@[expose] public section

/-!
# The result visible at an indexed suffix of the affine chain

By moving one step back, only the requests of a single affine return
are appended. The tape therefore has a canonical split into replies
for that step and a remainder for the lower sections.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.Faithful GI.Faithful.Ordinary.Elementary
open scoped List

variable {k b : ℕ}

structure Session (A : Solver k) (ha : Priced A b) where
  x : Input
  z : x.sample.t.Pairs
  h : History x k
  valid : x.sample.t.Valid x.F.leftover z
  short : x.sample.t.ShortList z
  good : Good x h.f (((Cursor.root x).walk A ha z).requests h.f)
  given : h.aligned (((Cursor.root x).walk A ha z).requests h.f)

namespace Session

variable {A : Solver k} {ha : Priced A b} (s : Session A ha)

def N := s.x.j.degree ^ 2

def atLevel (i : ℕ) := (Cursor.root s.x).seek (s.N + 1 - i)

def stage (i : ℕ) := (s.atLevel i).walk A ha s.z

def path (i : ℕ) : List (Job s.x k) := (s.stage i).requests s.h.f

def value (i : ℕ) : s.x.sample.t.Pairs := (s.stage i).run s.h.f

def state (i : ℕ) := s.h.showAt (s.path i) (s.value i)

def leg (i : ℕ) := Cursor.send A ha (s.atLevel (i+1)) (s.value i)

def asked (i : ℕ) : List (Job s.x k) := (s.leg i).requests s.h.f

theorem built (i : ℕ) : (s.atLevel i).Built := (Cursor.built _).seek _

theorem used (i : ℕ) : s.path i <+: ((Cursor.root s.x).walk A ha s.z).requests s.h.f :=
  (Cursor.root s.x).sub A ha s.z s.h.f _

theorem goodAt (i : ℕ) : Good s.x s.h.f (s.path i) :=
  fun q hq => s.good q ((s.used i).subset hq)

theorem validAt (i : ℕ) : s.x.sample.t.Valid (s.atLevel i).B (s.value i) :=
  Series.valid s.x.ht s.x.F.leftover_inside (A s.x.d s.x.hd) (ha s.x.d s.x.hd)
    s.z (s.atLevel i).above (s.atLevel i).series s.h.f s.valid (s.goodAt i)

theorem shortAt (i : ℕ) : s.x.sample.short (s.value i) :=
  Series.short s.x.ht s.x.F.leftover_inside (A s.x.d s.x.hd) (ha s.x.d s.x.hd)
    s.z (s.atLevel i).above (s.atLevel i).series s.h.f s.short

theorem initial :
    s.state 0 = false :: (Driver.frame (s.x.sample.pairs s.z) ++ s.h.tapeAt 0) := by
  obtain ⟨u,v⟩ := (Cursor.root s.x).finish A ha s.z s.h.f (s.N+1)
    ((Cursor.root s.x).limit.trans (Nat.le_succ _))
  change s.path 0 = [] at u
  change s.value 0 = s.z at v
  rw [state,u,v]
  exact s.h.done [] s.z (Nat.zero_le _)

theorem next (i : ℕ) (hi : i ≤ s.N) : (s.atLevel (i+1)).next = s.atLevel i := by
  unfold atLevel
  rw [show s.N + 1 - i = (s.N+1-(i+1))+1 by omega,Cursor.succ]

theorem follows (i : ℕ) (hi : i ≤ s.N) :
    s.path (i+1) = s.path i ++ s.asked i ∧ s.value (i+1) = (s.leg i).run s.h.f := by
  have h := (s.atLevel (i+1)).decompose A ha s.z s.h.f
  rw [s.next i hi] at h
  exact h

theorem hold (i : ℕ) (hi : i ≤ s.N) (h : (s.state i).headD false = true) :
    s.state (i+1) = s.state i := by
  rw [state,(s.follows i hi).1]
  exact s.h.stopped _ _ _ _ h

theorem bound (i : ℕ) (h : (s.state i).headD false = false) :
    (s.state i).length ≤ (2*s.x.sample.pairLimit+1 + (s.h.tapeAt 0).length)+1 := by
  have he := (s.h.ready _ _).mp h
  rw [state,s.h.done _ _ he,List.length_cons,List.length_append,Driver.frame_length]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (s.x.sample.pair_limit _ (s.shortAt i))) _)
    (s.h.length _)) _

theorem last (rem : List (Job s.x k))
    (split : s.h.pre ++ rem = ((Cursor.root s.x).walk A ha s.z).requests s.h.f) :
    s.state (s.N+1) = event
      (Driver.frame (s.x.sample.pairs (((Cursor.root s.x).walk A ha s.z).run s.h.f)) ++ s.h.tail)
      (questions s.x rem) := by
  rw [state,History.showAt,path,value,stage,atLevel,Nat.sub_self,Cursor.zero,← split,
    List.drop_append_length,History.tapeAt,List.length_append,
    List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
  rfl

end Session
end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
