module

public import Isomorphism.First.Quartic.Ordinary.Suspension.Driver

@[expose] public section

/-!
# Resource invariants for interrupted evaluations

A complete child returns into its caller with the unread tape untouched.
An incomplete child halts the entire computation and leaves an arbitrary
stack for the common cleanup. The same capacity bounds the slot and the
current saved word throughout the expanded run.
-/

namespace GI.Quartic.OrdinaryRAM.Suspension

open GI.RAM GI.RAM.QuarticSuspension GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {k d : ℕ} {B : Block} {s : State}

abbrev Log := List (Bits × Bits)

inductive Caller where
  | root
  | parent (saved stack : Bits)

namespace Caller

def stack : Caller → Bits
  | .root => []
  | .parent w z => push w z

def size : Caller → ℕ
  | .root => 0
  | .parent w _ => w.length

def returned (k : ℕ) (s : State) (tail y : Bits) : Caller → State
  | .root => stopped k s tail [] (false :: y) []
  | .parent w z => resumed k s tail z y w

end Caller

def price (cap : ℕ) := 256 * (1 + cap)

def Ends (k : ℕ) (s : State) (r : Caller) (tail y : Bits) : Log → State → Prop
  | [], z => z = r.returned k s tail y
  | e :: _, z => ∃ stack w, z = stopped k s [] stack (true :: e.1) w

structure Fits (cap fuel : ℕ) (h : Head) (r : Caller) (pre : Log) : Prop where
  slot : h.word.length + (tape pre).length + fuel ≤ cap
  saved : h.saved.length + fuel ≤ cap
  parent : r.size ≤ cap

def Solves (c : Control k) (B : Block) (s : State) (h : Head) (y : Bits)
    (l : Log) (fuel : ℕ) : Prop :=
  ∀ (pre rest : Log), l = pre ++ rest →
    ∀ (tail : Bits), (rest ≠ [] → tail = []) →
    ∀ (r : Caller) (cap : ℕ), Fits cap fuel h r pre →
    ∃ z, Segment c B (h.live k s (tape pre ++ tail) r.stack) z (price cap * fuel) ∧
      Ends k s r tail y rest z ∧
      (rest = [] → y.length ≤ h.word.length + (tape pre).length + fuel)

variable {c : Control k} {h : Head} {r : Caller} {pre : Log} {y : Bits} {l : Log}
  {fuel m cap : ℕ}

theorem Fits.lower (h₀ : Fits cap fuel h r pre) (le : m ≤ fuel) : Fits cap m h r pre :=
  ⟨(Nat.add_le_add_left le _).trans h₀.slot,(Nat.add_le_add_left le _).trans h₀.saved,h₀.parent⟩

theorem Fits.time (h₀ : Fits cap fuel h r pre) : fuel ≤ cap :=
  (Nat.le_add_left _ _).trans h₀.saved

theorem Solves.mono (h₀ : Solves c B s h y l fuel) (le : fuel ≤ m) : Solves c B s h y l m := by
  intro pre rest split tail ht r cap ok
  obtain ⟨z,run,out,hg⟩ := h₀ pre rest split tail ht r cap (ok.lower le)
  exact ⟨z,run.mono (Nat.mul_le_mul_left _ le),out,fun h => (hg h).trans
    (Nat.add_le_add_left le _)⟩

theorem tape_append (l r : Log) : tape (l ++ r) = tape l ++ tape r :=
  List.flatMap_append

def scale (B : Block) := factor B + 2

def cost (B : Block) (e : Call) := scale B * e.cost + 2

def fuelOf (B : Block) (l : List Call) (n : ℕ) := n + (l.map (cost B)).sum + 1

theorem fuel_le (l : List Call) (n : ℕ) (h : l.length ≤ n) :
    fuelOf B l (factor B * n) ≤ scale B * (n + (l.map Call.cost).sum) + 1 := by
  have he : (l.map (cost B)).sum = scale B * (l.map Call.cost).sum + 2 * l.length := by
    clear h
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,cost,
        Nat.mul_add,List.length_cons,Nat.mul_succ 2]
      omega
  rw [fuelOf,he,Nat.mul_add,show scale B * n = factor B * n + 2*n by rw [scale,Nat.add_mul]]
  omega

end GI.Quartic.OrdinaryRAM.Suspension
