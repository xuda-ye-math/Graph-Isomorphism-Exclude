module

public import GIReduce.Bound.LogSquared.Focused.Install
public import GIReduce.Bound.Height.Joined.Quartic.Settled

@[expose] public section

/-!
# Projected comparisons at the late stage

A trial stores its two input permutations and its decoder. The size
certificate is separate from exactness, so even a failed test has a
uniform cost bound. No estimate at the single-exponential scale is used.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

def Small (R : Frame j) (e : ℕ) (z : Trial F a G t) : Prop := by
  cases z with
  | empty => exact True
  | call x _ _ _ _ _ =>
    exact x.width^3 ≤ Early.degree j e ∧ ∀ i, Nat.card (x.B.fiber i) ≤ Early.letters R

structure Test (R : Frame j) (c : Rules) (w u work calls : ℕ) (G : Type) [Group G] (t : ℕ) where
  body : Dialogue R c w u (Answer G)
  short : ∀ f, Tables.Compact t (body.run f)
  price : ∀ f, body.localCost f ≤ work ∧ (body.requests f).length ≤ calls

def Test.Exact (T : Test R c w u work calls G t) (Y : Set G) : Prop :=
  ∀ f, Checks f T.body → values (T.body.run f) = Y

variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (U : Early.Space R c w u N e) (P : TablesAt R c w u N work calls) (fee : ℕ)

omit [Group Q] in
include main entry U in
theorem capacity (h : Nat.clog 2 (Nat.card Q) ≤ F.topLog) :
    Capacity R c w u N (Early.letters R) Q where
  width := U.width
  square := U.square
  bits := U.bits
  cap := U.cap
  base := U.base
  top := (h.trans entry.top).trans ((Early.ambient main y).trans
    (Nat.mul_le_mul_left _ U.reserve.ambient))
  index he := by
    have hh := Early.top main y
    rw [he,Nat.zero_add] at hh
    exact (h.trans entry.top).trans (hh.trans
      (Nat.pow_le_pow_right (by unfold CurrentTop.parameter; omega) U.reserve.index))

def effort (j : Internal d) (e fee work : ℕ) :=
  fee + Route.effort (Early.degree j e) (Early.degree j e) fee work

def count (j : Internal d) (e calls : ℕ) :=
  Route.count (Early.degree j e) (Early.degree j e) calls

def reject : Test R c w u work calls G t where
  body := .done none
  short _ := fun _ h => by contradiction
  price _ := ⟨Nat.zero_le _,Nat.zero_le _⟩

def check (z : Trial F a G t) (hz : Small R e z) :
    Test R c w u (effort j e fee work) (count j e calls) G t := by
  cases z with
  | empty => exact reject
  | call x data l r target decode =>
    letI := x.faithful.decidableEq
    let V := capacity main y entry U data.top
    exact if ht : x.test = true then
      let D := Diagonal.run P V U.packets x hz.1 data.classBound hz.2 ht l r fee
      { body := D.bind fun b => .done (Tables.shrink target (decode b))
        short := fun f => by
          rw [Query.run_bind]
          exact Tables.shrink_compact _ _
        price := fun f => by
          rw [Query.localCost_bind,Query.localCost,add_zero,Query.requests_bind,
            Query.requests,List.append_nil]
          exact Diagonal.price P V U.packets x hz.1 data.classBound hz.2 ht l r fee f }
    else reject

theorem check_exact (z : Trial F a G t) (hz : Small R e z) {Y : Set G} (h : z.Exact Y) :
    (check main y entry U P fee z hz).Exact Y := by
  intro f hf
  cases z with
  | empty => exact (show Y = ∅ from h).symm
  | call x data l r target decode =>
    let := x.faithful.decidableEq
    unfold Checks at hf
    simp only [check,dite_eq_left h.1,Query.requests_bind,Query.requests,List.append_nil,
      Query.run_bind,Query.run] at hf ⊢
    exact (Tables.shrink_exact target _).trans (h.2 _
      (Diagonal.correct P (capacity main y entry U data.top) U.packets x hz.1
        data.classBound hz.2 h.1 l r fee f hf))

end GI.LogSquared.Wide.Joined
end
