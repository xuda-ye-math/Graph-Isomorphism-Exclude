module

public import GITheory.Auxiliary.SingleExponential.Central.Edges
public import GITheory.Auxiliary.SingleExponential.Central.Terminal
public import GITheory.Auxiliary.SingleExponential.Central.Kronecker

@[expose] public section

/-!
# Propagation of a block along the cuts

The adjacency equations are linear even when a source has several targets.
Each single edge carries a unit. Hence a block is known at one end exactly
when it is known at the other. The two terminal tests then determine the
whole family from one unrestricted matrix.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Cut.Atlas

open Matrix Equiv
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {K : Subgroup (Perm X)}
    (T : Atlas K) {F B M : Type} [Field F] [Fintype M] [DecidableEq M]
    [Fintype B] [DecidableEq B] (m : K →* GL M F)

open scoped Classical in
def weight (B : Type) [DecidableEq B] (i j : T.J) : Matrix (B × M) (B × M) F :=
  if h : ∃ w, T.Edge i j w then (1 : Matrix B B F) ⊗ₖ (m h.choose).val else 0

variable {T} {i j : T.J} {w : K}

omit [Fintype B] in
theorem Edge.weight_eq (e : T.Edge i j w) :
    T.weight m B i j = (1 : Matrix B B F) ⊗ₖ (m w).val := by
  have h : ∃ v, T.Edge i j v := ⟨w,e⟩
  rw [weight,dite_eq_left h,e.unique h.choose_spec]

theorem Edge.cancel (e : T.Edge i j w) :
    IsUnit (T.weight m B i j) := ⟨Tensor.right B (m w), (e.weight_eq m).symm⟩

variable (T)

def route (g : K) (U : Matrix B B F) (j : T.J) := U ⊗ₖ (m (T.step j g)).val

omit [Fintype B] [DecidableEq B] in
@[simp] theorem route_start (g : K) (U : Matrix B B F) :
    T.route m g U T.start = U ⊗ₖ (m g).val := by rw [route,first]

omit [Fintype B] [DecidableEq B] in
@[simp] theorem route_finish (g : K) (U : Matrix B B F) :
    T.route m g U T.finish = U ⊗ₖ (1 : Matrix M M F) := by rw [route,last,map_one]; rfl

def Follows (g : K) (S : T.J → Matrix (B × M) (B × M) F) : Prop :=
  ∀ i j, T.weight m B i j * S j =
    S i * T.weight m B (T.shift.act i g) (T.shift.act j g)

theorem follows (g : K) (U : Matrix B B F) : T.Follows m g (T.route m g U) := by
  intro i j
  by_cases h : ∃ w, T.Edge i j w
  · obtain ⟨w,h⟩ := h
    rw [h.weight_eq m,(h.translate g).weight_eq m,route,route,
      ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,
      ← Units.val_mul,← Units.val_mul,← map_mul,← map_mul,
      ← mul_assoc (T.step i g),mul_inv_cancel_left]
  have h' : ¬ ∃ w, T.Edge (T.shift.act i g) (T.shift.act j g) w := by
    rintro ⟨w,e⟩
    apply h
    have he := e.translate g⁻¹
    simp only [RightAction.act_inv] at he
    exact ⟨_,he⟩
  rw [weight,weight,dite_eq_right h,dite_eq_right h',zero_mul,mul_zero]

theorem forced [Nonempty M] {n : ℕ} (e : M ≃ Fin n) (g : K)
    (S : T.J → Matrix (B × M) (B × M) F) (h : T.Follows m g S)
    (hg : (1 : Matrix B B F) ⊗ₖ Terminal.gate e * S T.finish =
      S T.finish * (1 : Matrix B B F) ⊗ₖ Terminal.gate e)
    (hr : (1 : Matrix B B F) ⊗ₖ Terminal.rotate e * S T.finish =
      S T.finish * (1 : Matrix B B F) ⊗ₖ Terminal.rotate e) :
    ∃ U : Matrix B B F, S = T.route m g U := by
  obtain ⟨U,hU⟩ := Terminal.forced e _ hg hr
  let P := fun j => S j = T.route m g U j
  have propagate (i j : T.J) (w : K) (a : T.Edge i j w) : P i ↔ P j := by
    have l : IsUnit (T.weight m B i j) := a.cancel m
    have r : IsUnit (T.weight m B (T.shift.act i g) (T.shift.act j g)) :=
      (a.translate g).cancel m
    unfold P
    rw [← r.mul_left_inj,← h,← T.follows m g U,l.mul_right_inj]
  have link := T.connected (fun j => P T.start ↔ P j) Iff.rfl
    (fun i j w hw hi => hi.trans (propagate i j w hw))
  have ht : P T.finish := by unfold P; rw [route_finish]; exact hU
  exact ⟨U,funext fun j => (link j).mp ((link T.finish).mpr ht)⟩

end GI.Auxiliary.SingleExponential.Central.Cut.Atlas
