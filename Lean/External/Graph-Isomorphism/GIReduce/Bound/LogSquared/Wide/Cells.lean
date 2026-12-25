module

public import GIReduce.Bound.LogSquared.Wide.Single

@[expose] public section

/-!
# Intersect two optional cells and pass to a subgroup

A pullback along a subgroup inclusion uses the same two bases.
In particular the width and degree allowances do not increase.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
variable {j : Internal d} {F : Frame j} {c : Rules} {w N t : ℕ}
    {C : Base d (width d w) μ}
namespace Room
open GI.Tables GI.Vector.Homogeneous.Terminal
variable (h : Room F c w C N t)
    (R : Numbered k s G) (rels : List G) (hr : listGroup rels = μ.ker)

def meet : Answer G → Answer G → Query (fun r : Packet F c w => r.val.Reply) (Answer G)
  | some x,some y =>
    let r := h.single x y
    .ask r fun z => .done (h.recover R rels x y (limitReply r.val z))
  | _,_ => .done none

variable (x y : Answer G) (f : ∀ r : Packet F c w, r.val.Reply)

theorem meet_trace :
    let Q := h.meet R rels x y
    Compact s (Q.run f) ∧ (Q.requests f).length ≤ 1 ∧
      ∀ r ∈ Q.requests f, r.val.sourceDegree ≤ N^3 := by
  cases x <;> cases y <;>
    try exact ⟨fun _ he => by contradiction,Nat.zero_le _,fun _ e => False.elim (List.not_mem_nil e)⟩
  rename_i x y
  refine ⟨shrink_compact R _,le_rfl,?_⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact h.single_degree x y

include hr in
theorem meet_exact (hx : Stable μ.ker (GeneratorCoset.interpret x).solutions)
    (hy : Stable μ.ker (GeneratorCoset.interpret y).solutions)
    (ok : ∀ r ∈ (h.meet R rels x y).requests f, r.val.Good (f r)) :
    Exact ((h.meet R rels x y).run f)
      ((GeneratorCoset.interpret x).solutions ∩ (GeneratorCoset.interpret y).solutions) := by
  cases x with
  | none => exact (Set.empty_inter _).symm
  | some x =>
    cases y with
    | none => exact (Set.inter_empty _).symm
    | some y =>
      let r := h.single x y
      have he := ok r List.mem_cons_self
      change Exact (h.recover R rels x y (limitReply r.val (f r))) _
      rw [limitReply_eq r.val _ he]
      exact h.recover_exact R rels hr x y (f r) hx hy he

end Room

variable {H : Type} [Group H] (i : H →* G)

def Base.pull (A : Base d D μ) : Base d D (μ.comp i) :=
  { A with
    embed := A.embed.comp i
    kernel := by
      ext g
      exact show i g ∈ μ.ker ↔ i g ∈ (A.quotient.comp A.embed).ker by rw [A.kernel] }

theorem Room.pull (h : Room F c w C N t) : Room F c w (C.pull i) N t :=
  ⟨h.limit,h.min,h.topDegree,h.localDegree,h.rows,h.generators,h.relations,
    h.cyclic,h.other,h.bits,h.top,h.degree,h.index⟩

end GI.LogSquared.Wide
