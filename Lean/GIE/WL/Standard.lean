module

public import GIE.WL.Names

@[expose] public section

/-! # Three-dimensional Weisfeiler--Leman on the unpadded vertex set -/

noncomputable section
namespace GIE.WL

open GI GI.RAM.First.Image GIE.Closure Equiv

abbrev Triple (V : Type) := V × V × V
abbrev Name (V : Type) := Triple V → ℕ
abbrev Joint := ℕ ×ₗ ℕ ×ₗ ℕ

variable {V : Type}

def atom (F : SimpleGraph V) (w : Triple V) : Lex (Fin 6 → ℕ) :=
  toLex fun i =>
    if i.val = 0 then bit (w.1 = w.2.1) else
    if i.val = 1 then bit (w.1 = w.2.2) else
    if i.val = 2 then bit (w.2.1 = w.2.2) else
    if i.val = 3 then bit (F.Adj w.1 w.2.1) else
    if i.val = 4 then bit (F.Adj w.1 w.2.2) else bit (F.Adj w.2.1 w.2.2)

/-- The same replacement vertex contributes all three coordinates. -/
def joint (c : Name V) (w : Triple V) (z : V) : Joint :=
  toLex (c (z,w.2.1,w.2.2),toLex (c (w.1,z,w.2.2),c (w.1,w.2.1,z)))

variable [Fintype V]

def signature (c : Name V) (w : Triple V) : ℕ ×ₗ List Joint :=
  toLex (c w,rows (joint c w))

def update (c : Name V) : Name V := dense (signature c)

def sequence (F : SimpleGraph V) := rounds update (dense (atom F))

theorem update_order (c : Name V) (x y : Triple V) :
    update c x < update c y ↔
      c x < c y ∨ c x = c y ∧ rows (joint c x) < rows (joint c y) := by
  rw [update,dense_lt,Prod.Lex.lt_iff]
  rfl

/-- A stationary partition is the first round with no new split. -/
def Stops (F : SimpleGraph V) (i : ℕ) :=
  ∀ x y, sequence F i x = sequence F i y → sequence F (i+1) x = sequence F (i+1) y

theorem refines (F : SimpleGraph V) (i : ℕ) (x y : Triple V)
    (e : sequence F (i+1) x = sequence F (i+1) y) :
    sequence F i x = sequence F i y := by
  apply le_antisymm
  · exact not_lt.mp (fun l => ((update_order _ _ _).mpr (.inl l)).ne e.symm)
  · exact not_lt.mp (fun l => ((update_order _ _ _).mpr (.inl l)).ne e)

theorem stationary {F : SimpleGraph V} {i : ℕ} (s : Stops F i) :
    update (sequence F i) = sequence F i := by
  have q (x y) : sequence F i x < sequence F i y ↔
      signature (sequence F i) x < signature (sequence F i) y := by
    rw [← dense_lt (f := signature (sequence F i))]
    refine ⟨fun l => (update_order _ _ _).mpr (.inl l), fun h => ?_⟩
    rcases (update_order _ _ _).mp h with l | ⟨e,_⟩
    · exact l
    · exact (h.ne (s x y e)).elim
  symm
  cases i with
  | zero => exact dense_congr (fun _ _ => dense_lt.symm.trans (q _ _))
  | succ i => exact dense_congr (fun _ _ => dense_lt.symm.trans (q _ _))

end GIE.WL
