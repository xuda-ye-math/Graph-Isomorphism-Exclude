module

public import GITheory.LogSquared.Classical.Spanning
public import GITheory.LogSquared.Classical.Chain

@[expose] public section

/-!
# Fixed coordinate order for the scan

Each pass uses the original action on the same ambient vector space.
It keeps the current list when the sum vanishes on every vector.
-/

namespace GI.LogSquared.Classical.Natural
open Module

def Ix : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ Ix n

instance ixFinite : (n : ℕ) → Fintype (Ix n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => let _ := ixFinite n; inferInstanceAs (Fintype (Unit ⊕ Ix n))

instance ixEq : (n : ℕ) → DecidableEq (Ix n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => let _ := ixEq n; inferInstanceAs (DecidableEq (Unit ⊕ Ix n))

instance ixNonempty (n : ℕ) : Nonempty (Ix n) := by
  cases n with
  | zero => exact ⟨()⟩
  | succ n => exact ⟨Sum.inl ()⟩

theorem ix_card (n : ℕ) : Fintype.card (Ix n) = n+1 := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (Unit ⊕ Ix n) = _
    rw [Fintype.card_sum,Fintype.card_unit,ih,add_comm]

variable {p : ℕ} [Fact p.Prime] {F K V : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    {ι : Type} [Fintype ι] [DecidableEq ι] (l : Dual (ZMod p) F)

def pass (P : Pair (Unit ⊕ ι) F K V) (s : List V) : List V :=
  let t := s.map (project P.translation (coordinate l) (fun _ => 1))
  if ∀ y ∈ t, y = 0 then s else t

def scan : (n : ℕ) → Pair (Ix n) F K V → List V → List V
  | 0, _, s => s
  | n+1, P, s =>
    let Q : Pair (Unit ⊕ Ix n) F K V := P
    scan n (Pair.ofFull Q.linear) (pass l Q s)

theorem scan_length (n : ℕ) (P : Pair (Ix n) F K V) (s : List V) :
    (scan l n P s).length = s.length := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [scan,ih]
    simp only [pass]
    split <;> simp

end GI.LogSquared.Classical.Natural

