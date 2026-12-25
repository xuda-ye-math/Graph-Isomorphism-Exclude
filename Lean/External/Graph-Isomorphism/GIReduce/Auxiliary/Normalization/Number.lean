module

public import GIReduce.Auxiliary.Normalization.Letters

@[expose] public section

/-!
# Explicit numbering of equal-sized fibers

The order within each fiber is inherited from the supplied list.
The quotient needs decidable equality, not canonical representatives.
-/

namespace GI.Auxiliary.Normalization

namespace Number

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  (p : X → Y) (l : List X) (hl : ∀ x, x ∈ l)

def index (s : List X) (hs : ∀ x, x ∈ s) (hd : s.Nodup) : X ≃ Fin s.length where
  toFun x := ⟨s.idxOf x,List.idxOf_lt_length_iff.mpr (hs x)⟩
  invFun := s.get
  left_inv _ := List.getElem_idxOf _
  right_inv i := Fin.ext (List.get_idxOf hd i)

abbrev Fiber (y : Y) := {x // p x = y}

def row (y : Y) : List (Fiber p y) :=
  let t := l.filter (fun x => decide (p x = y))
  (t.attach.map fun x => (⟨x.val,by
    have hx := x.property
    simp only [t,List.mem_filter,decide_eq_true_eq] at hx
    exact hx.2⟩ :
    Fiber p y)).dedup

include hl in
theorem full (y : Y) (x : Fiber p y) : x ∈ row p l y := by
  have hm : x.val ∈ l.filter (fun z => decide (p z = y)) := List.mem_filter.mpr ⟨hl x.val,decide_eq_true x.property⟩
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨x.val,hm⟩,List.mem_attach _ _,rfl⟩)

def number (y : Y) : Fiber p y ≃ Fin (row p l y).length :=
  index _ (full p l hl y) (by unfold row; exact List.nodup_dedup _)

include hl in
theorem length (y : Y) : (row p l y).length = Nat.card (Fiber p y) :=
  (Nat.card_fin _).symm.trans (Nat.card_congr (number p l hl y).symm)

variable (a : Y) (he : ∀ y, Nat.card (Fiber p y) = Nat.card (Fiber p a))

def columns := (row p l a).length

def color (y : Y) : Fiber p y ≃ Fin (columns p l a) :=
  (number p l hl y).trans (finCongr ((length p l hl y).trans
    ((he y).trans (length p l hl a).symm)))

def read : X ≃ Y × Fin (columns p l a) :=
  (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaEquivProdOfEquiv (color p l hl a he))

theorem read_row (x : X) : (read p l hl a he x).1 = p x := rfl

include hl he in
theorem wide (h : ¬ Function.Injective p) : 2 ≤ columns p l a := by
  by_contra! hn
  apply h
  intro x z e
  let b : Fiber p (p x) := ⟨x,rfl⟩
  let c : Fiber p (p x) := ⟨z,e.symm⟩
  have heq : color p l hl a he _ b = color p l hl a he _ c := by
    apply Fin.ext
    have hb := (color p l hl a he _ b).isLt
    have hc := (color p l hl a he _ c).isLt
    omega
  exact congrArg Subtype.val ((color p l hl a he _).injective heq)

end Number

end GI.Auxiliary.Normalization
