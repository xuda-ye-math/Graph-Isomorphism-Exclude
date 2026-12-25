module

public import Isomorphism.First.Caller.Dispatch.Interface

@[expose] public section

/-!
# A common alignment step for every block size

The two branches in the mathematical dispatcher use the same parent
transporter. Its failure has no calls. On a successful long block the
reserve already covers the full numeric cap of the image search.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Split

open GI.Tables GI.Faithful

variable {G : Type} [Group G] {n m d s a : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (t : Tables.Input G) (hd : 1 ≤ d)
    (p : Layer ρ σ) (i j : Fin m) (c : Cells G n) (u : G)
    (hn : n ≤ t.rows) (hp : (p.children i).action.Primitive)
    (M : PrimitiveService r d a)

def overhead (a : ℕ) (r : Rates) :=
  (if (p.children i).points.length ≤ d then p.prepare R i t else p.units R i t a) *
    t.measure R ^ r.operation

def allowance (a : ℕ) :=
  if (p.children i).points.length ≤ d then 0 else limit R t a

def continuation : One.Dialogue r R t :=
  if hl : (p.children i).points.length ≤ d then p.align R i c u r t hl
  else p.dispatch R i c u t hd hn hp hl M

theorem resolve_eq :
    p.resolve R i j c t hd hn hp M =
      .charge (overhead R t p i a r)
        (match transporter R σ i j with
        | none => .done none
        | some z => continuation R t hd p i c z.rep hn hp M) := by
  by_cases hl : (p.children i).points.length ≤ d
  · simp only [Layer.resolve,hl,dite_true,Layer.expand,overhead,ite_true,continuation]
    cases transporter R σ i j <;> rfl
  · simp only [Layer.resolve,hl,dite_false,overhead,ite_false,continuation]
    cases transporter R σ i j <;> rfl

theorem reserve_le (a : ℕ) (r : Rates) :
    allowance R t p i a ≤ overhead R t p i a r := by
  unfold allowance overhead
  by_cases hl : (p.children i).points.length ≤ d
  · rw [ite_eq_left hl]
    exact Nat.zero_le _
  rw [ite_eq_right hl,ite_eq_right hl]
  have hN : 0 < t.measure R := lt_of_lt_of_le (by decide) (t.min_measure R)
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hN))
  have hu (q k : ℕ) : q ≤ Bounded.reserve q k :=
    (Nat.le_succ q).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have hh := hu (limit R t a) (Layer.stabilizerList R σ i).length
  unfold Layer.units
  omega

end GI.Graph.FirstPlans.Frame.Layers.Split
