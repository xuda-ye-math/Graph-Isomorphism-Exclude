module

public import GIE.Race.Tape

@[expose] public section

/-! # Pay only through the first affordable successful choice -/

noncomputable section
namespace GIE.Race

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.LogSquared.Feedback GIE.Trees GIE.Anchors
open scoped Classical

variable {b t k s : α → ℕ} {f : α → Groups.Input}
open GIE.Parameters
variable {z : ∀ i, Key (f i)}

def size (u : Data) := space u.order (stop u)
def price (u : Data) := (chosen u).t

theorem fits (u : Data) : u.word.length ≤ size u ∧ 2^stop u ≤ size u := by
  have h := room u.order (stop u)
  have g := word_size u
  unfold size
  omega

theorem base : Paid size price (fun u => u.word.length) :=
  (Paid.input _ _).mono fun u => (fits u).1

theorem power : Paid size price (fun u => 2^stop u) :=
  (Paid.input _ _).mono fun u => (fits u).2

theorem stages : Paid size price stop := power.mono (fun _ => Nat.lt_two_pow_self.le)

theorem sizes : Paid (fun z : Positions stop => size z.1) (fun z => price z.1)
    (fun z => (tape z.1 z.2.val).length) := by
  apply (pull_paid (((base.add stages).add power).add (.const _ _ 3))
    (fun z : Positions stop => z.1)).mono
  intro z
  have l := z.2.isLt
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) l.le
  simp only [tape,List.length_cons,List.length_append,Codec.nat_length]
  omega

theorem search : Implements 0 size price Groups.Input.word (fun u => (chosen u).expanded) := by
  have g := iterate (k := 0) (w := tape) stages (transform advance sizes)
    (fun i j h => decide_eq_true (before h)) (fun i => decide_eq_false (not_not.mpr (at_stop i)))
  have v := compose (transform start base) g
  exact compose v (transform finish (output_paid v base))

theorem implementation (classification : GI.CFSG) :
    Implements 0 size price Groups.Input.word (fun u => (chosen u).output) := by
  have h := (Attempt.run classification 0).pull chosen
  exact compose search (h.cost (output_paid search base))

theorem convert (u : Data) (a c : ℕ) {t b k : ℕ} (h : Successful u.G u.H t b k) :
    LogSquaredBudget a c (size u) (price u) ≤ budget (a+c) (9*c) u.order t k := by
  have v : (Nat.clog 2 (price u + 2))^2 ≤ stop u :=
    (Nat.le_add_right _ ((chosen u).k * Nat.clog 2 (u.order+2))).trans_eq (exact_rank u)
  exact (Anchors.convert (n := u.order) a c v).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (best h))))

end GIE.Race
