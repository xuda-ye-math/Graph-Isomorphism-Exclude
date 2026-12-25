module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Reach

@[expose] public section

/-!
# One old walk and one walk per possible last edge

The predecessor itself indexes the options. Equality with the
destination denotes the old walk. Coherence of the shorter walks
makes the transport law independent of the chosen prefixes.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

namespace Network

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C) {i j k l : I} {g h : G}

structure Guide where
  take : ∀ {n i j}, N.Reach n i j → N.Walk i j
  bound : ∀ {n i j} (e : N.Reach n i j), (take e).length ≤ n

def Last (n : ℕ) (i j k : I) := N.Reach n i k ∧ (k = j ∨ N.adj k j)
abbrev Arrival (n : ℕ) (i j : I) := {k // N.Last n i j k}

variable {N} {n : ℕ}

theorem Last.shift (a : N.Last n i j k) (g : G) :
    N.Last n (N.ρ.act i g) (N.ρ.act j g) (N.ρ.act k g) :=
  ⟨a.1.shift g,a.2.imp (congrArg fun x => N.ρ.act x g) (fun e => N.shift e g)⟩

theorem Last.reach (a : N.Last n i j k) : N.Reach (n+1) i j := by
  rcases a.2 with rfl|e
  · exact a.1.mono (Nat.le_succ _)
  exact a.1.push e

theorem last_iff : N.Reach (n+1) i j ↔ ∃ k, N.Last n i j k := by
  constructor
  · rintro ⟨a,h⟩
    cases a with
    | nil => exact ⟨_,N.self _ _,Or.inl rfl⟩
    | @push k _ b e =>
      rw [Walk.length] at h
      exact ⟨k,⟨b,Nat.le_of_succ_le_succ h⟩,Or.inr e⟩
  rintro ⟨k,e⟩
  exact e.reach

namespace Arrival

variable (a : N.Arrival n i j)

def shift (g : G) : N.Arrival n (N.ρ.act i g) (N.ρ.act j g) :=
  ⟨_,a.property.shift g⟩

def move {r s : I} (p : N.ρ.act i g = r) (q : N.ρ.act j g = s) : N.Arrival n r s :=
  ⟨N.ρ.act a.val g,by subst r s; exact a.property.shift g⟩

theorem move_val {r s : I} (p : N.ρ.act i g = r) (q : N.ρ.act j g = s) :
    (a.move p q).val = N.ρ.act a.val g := rfl

def bijection {r s : I} (p : N.ρ.act i g = r) (q : N.ρ.act j g = s) :
    N.Arrival n i j ≃ N.Arrival n r s where
  toFun a := a.move p q
  invFun b := b.move ((N.ρ.act_eq_iff ..).mp p) ((N.ρ.act_eq_iff ..).mp q)
  left_inv _ := Subtype.ext (N.ρ.act_inv _ _)
  right_inv _ := Subtype.ext (N.ρ.inv_act _ _)

end Arrival

namespace Guide

variable (D : N.Guide)

open Classical in
def walk (a : N.Arrival n i j) : N.Walk i j :=
  if e : a.val = j then e ▸ D.take a.property.1
  else (D.take a.property.1).push (a.property.2.resolve_left e)

def arc (a : N.Arrival n i j) := (D.walk a).arc

theorem old (e : N.Reach n i j) :
    D.walk (⟨j,e,Or.inl rfl⟩ : N.Arrival n i j) = D.take e := by
  rw [walk,dite_eq_left rfl]

theorem edge (r : N.Reach n i k) (e : N.adj k j) :
    D.walk (⟨k,r,Or.inr e⟩ : N.Arrival n i j) = (D.take r).push e := by
  rw [walk,dite_eq_right (show k ≠ j from fun h => N.cross e (congrArg N.side h))]

theorem short (a : N.Arrival n i j) : (D.walk a).length ≤ n+1 := by
  obtain ⟨k,r,p⟩ := a
  rcases p with rfl|e
  · rw [D.old r]
    exact (D.bound r).trans (Nat.le_succ _)
  rw [D.edge r e,Walk.length]
  exact Nat.succ_le_succ (D.bound r)

theorem one (a : N.Arrival n i j) : (D.arc a).out false 1 (N.M.unit i) = N.M.unit j :=
  (D.walk a).one

variable (c : N.Coherent n)
include c

theorem covers (p : N.Walk i j) (h : p.length ≤ n+1) :
    ∃ a : N.Arrival n i j, D.arc a = p.arc := by
  cases p with
  | nil =>
    refine ⟨⟨_,N.self _ _,Or.inl rfl⟩,?_⟩
    rw [arc,D.old (N.self n i)]
    exact c _ _ (D.bound _) (by simp [Walk.length])
  | @push k _ b e =>
    rw [Walk.length] at h
    have r : N.Reach n i k := ⟨b,Nat.le_of_succ_le_succ h⟩
    refine ⟨⟨k,r,Or.inr e⟩,?_⟩
    rw [arc,D.edge r e,Walk.arc,Walk.arc,c (D.take r) b (D.bound _) (Nat.le_of_succ_le_succ h)]

theorem law (a : N.Arrival n i j) (g : G) :
    Law g (N.step i g) (N.step j g) (D.arc a) (D.arc (a.shift g)) := by
  obtain ⟨k,r,p⟩ := a
  rcases p with rfl|e
  · have h := (D.take r).law g
    rw [c ((D.take r).shift g) (D.take (r.shift g))
      (by rw [Walk.shift_length]; exact D.bound r) (D.bound _)] at h
    rw [arc,D.old r,arc,Arrival.shift,D.old (r.shift g)]
    exact h
  have h := (D.take r).law g
  rw [c ((D.take r).shift g) (D.take (r.shift g))
    (by rw [Walk.shift_length]; exact D.bound r) (D.bound _)] at h
  rw [arc,D.edge r e,Walk.arc,arc,Arrival.shift,D.edge (r.shift g) (N.shift e g),Walk.arc]
  exact h.trans (N.law e g)

theorem move {r s : I} (a : N.Arrival n i j)
    (p : N.ρ.act i g = r) (q : N.ρ.act j g = s) :
    Law g (Step.fromMotion N.M p) (Step.fromMotion N.M q) (D.arc a) (D.arc (a.move p q)) := by
  subst r s
  exact D.law c a g

end Guide

end Network
end GI.Auxiliary.SingleExponential.Operators.Paths
