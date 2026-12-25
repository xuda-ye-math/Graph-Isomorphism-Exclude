module

public import GIReduce.Table.Fixed.Split.Build

@[expose] public section

/-!
# Bounded descent to the first normal factor

Keeping the current upper endpoint turns the recursive first-factor
algorithm into a fixed iteration. A chief interval is stationary. Each
other step decreases the subgroup rank strictly.
-/

namespace GI.RAM.First.Image

open GI.Tables.Fixed

variable {d k : ℕ} {x : ImageTask d k}

structure Cursor (x : ImageTask d k) where
  upper : Node x
  strict : (Node.bot x).group < upper.group

def start (x : ImageTask d k) : Cursor x := ⟨Node.top x,Node.proper x⟩

def select (U : Node x) (h : (Node.bot x).group < U.group) :
    Verdict (Node.bot x) U → Cursor x
  | .chief _ => ⟨U,h⟩
  | .split M low _ => ⟨M,low⟩

def step (D : Splitter d k) (c : Cursor x) : Cursor x :=
  select c.upper c.strict (D.ask x (Node.bot x) c.upper c.strict).1

theorem descent (D : Splitter d k) (n : ℕ) (c : Cursor x) (hr : c.upper.rank < n) :
    ((step D)^[n] c).upper.gens = (D.first x c.upper c.strict).1.gens := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    obtain ⟨U,h⟩ := c
    change U.rank < n+1 at hr
    change ((step D)^[n+1] (Cursor.mk U h)).upper.gens = (D.first x U h).1.gens
    rw [Splitter.first]
    cases e : D.ask x (Node.bot x) U h with
    | mk v cost =>
      cases v with
      | chief he =>
        have stop : step D (Cursor.mk U h) = Cursor.mk U h := by
          simp only [step,e,select]
        rw [Function.iterate_fixed stop]
        rfl
      | split M low high =>
        have next : step D (Cursor.mk U h) = Cursor.mk M low := by
          simp only [step,e,select]
        rw [Function.iterate_succ_apply,next]
        exact ih ⟨M,low⟩ ((M.rank_mono U high).trans_le (Nat.le_of_lt_succ hr))

def walk (D : Splitter d k) (x : ImageTask d k) (i : ℕ) :=
  (step D)^[i] (start x)

theorem terminal (D : Splitter d k) (x : ImageTask d k) :
    (walk D x (x.b*x.b+1)).upper.gens = (D.finder.choose x).1.gens :=
  descent D _ (start x) (Nat.lt_succ_of_le (by rw [← pow_two]; exact Node.rank_bound _))

end GI.RAM.First.Image
