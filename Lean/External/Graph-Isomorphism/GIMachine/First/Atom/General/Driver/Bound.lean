module

public import GIMachine.First.Atom.General.Driver.Relay

@[expose] public section

/-!
# Decreasing degree and a common space bound

The current request has two generator lists. A child can replace
either with as many as the old degree squared. The width follows
both lengths and this square while the selector parameter stays
unchanged throughout the recursion.
-/

namespace GI.RAM.First.Atom.General

open Formula Image

variable {C : Selector}

def rank : Option (Task C) → ℕ
  | none => 0
  | some j => j.q.v.n+1

def width (x : Task C) := max (max x.q.s.length x.q.t.length) (x.q.v.n ^ 2)

def span (x : Task C) := width x+1+width x*((x.q.v.n+1)*(x.q.v.n+1))

def capacity : Option (Task C) → ℕ
  | none => 0
  | some x => x.d+1+(x.q.v.n+1+(span x+span x))+(x.q.v.n+1)*(x.q.v.n+1)

def Smaller (next : Task C → Option (Task C)) : Prop :=
  ∀ x y, next x = some y → y.q.v.n < x.q.v.n ∧ y.q.s.length ≤ x.q.v.n ^ 2 ∧
    y.q.t.length ≤ x.q.v.n ^ 2 ∧ y.d = x.d

variable {next : Task C → Option (Task C)}

theorem Smaller.bound (h : Smaller next) (x : Task C) :
    capacity (next x) ≤ capacity (some x) := by
  cases e : next x with
  | none => exact Nat.zero_le _
  | some y =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h x y e
    have hw : width y ≤ width x :=
      (max_le (max_le h₂ h₃) (Nat.pow_le_pow_left h₁.le 2)).trans (le_max_right _ _)
    have hn := Nat.succ_le_succ h₁.le
    have hm := Nat.mul_le_mul hn hn
    have hs : span y ≤ span x := Nat.add_le_add (Nat.succ_le_succ hw) (Nat.mul_le_mul hw hm)
    rw [capacity,capacity,h₄]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add hn (Nat.add_le_add hs hs)) _) hm

theorem input_bound (x : Option (Task C)) : (request x).length ≤ capacity x := by
  cases x with
  | none => exact le_rfl
  | some j =>
    rw [request,capacity,List.length_append,List.length_append,List.length_append,
      Codec.nat_length,Codec.nat_length]
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    apply Nat.add_le_add
    · apply Route.packed_bound
      rw [List.length_map]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · apply Route.packed_bound
      rw [List.length_map]
      exact (le_max_right _ _).trans (le_max_left _ _)

theorem output_bound (x : Option (Task C)) : (response x).length ≤ capacity x := by
  cases x with
  | none => exact le_rfl
  | some j =>
    rw [response,capacity,← pow_two]
    exact (Tables.Size.permutation le_rfl _).trans (Nat.le_add_left _ _)

variable {α : Type} {Γ : Context α}

theorem max_num {m n : α → ℕ} (hm : Num Γ m) (hn : Num Γ n) :
    Num Γ (fun a => max (m a) (n a)) :=
  (hm.iteLe hn hn hm).congr (fun _ => Nat.max_def.symm)

theorem capacity_num (x : α → Task C) (hn : Num Γ (fun a => (x a).q.v.n))
    (hs : PermList Γ (fun a => (x a).q.s.map (x a).q.v.act))
    (ht : PermList Γ (fun a => (x a).q.t.map (x a).q.v.act))
    (hd : Num Γ (fun a => (x a).d)) : Num Γ (fun a => capacity (some (x a))) := by
  have hl : Num Γ (fun a => (x a).q.s.length) := hs.count.congr (fun _ => List.length_map _)
  have hr : Num Γ (fun a => (x a).q.t.length) := ht.count.congr (fun _ => List.length_map _)
  have hq : Num Γ (fun a => (x a).q.v.n ^ 2) := (hn.mul hn).congr (fun _ => (pow_two _).symm)
  have hw := max_num (max_num hl hr) hq
  have h := hn.add (Num.const _ 1)
  have m := h.mul h
  have size := (hw.add (Num.const _ 1)).add (hw.mul m)
  exact ((hd.add (Num.const _ 1)).add (h.add (size.add size))).add m

end GI.RAM.First.Atom.General
