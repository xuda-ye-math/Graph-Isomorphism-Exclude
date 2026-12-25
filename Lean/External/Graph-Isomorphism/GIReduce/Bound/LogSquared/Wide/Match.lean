module

public import GIReduce.Bound.LogSquared.Wide.Assignment

@[expose] public section

/-!
# One unpriced table step over frame packets

The empty case generates no packet, even for an inconsistent input
table. Compactness and trace bounds are unconditional on the replies.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
variable {j : Internal d} {F : Frame j} {c : Rules} {w N t : ℕ}
    {C : Base d (width d w) μ}
namespace Room
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.LogSquared.Star (tops covers left_inside right_inside)
variable (h : Room F c w C N t)
    {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (p : Layer ρ σ) (a : Fin m)
    (x : Cells G n) (u : G) (l : List (σ.stabilizer a))
    (hl : Image.Covers (p.children a).action l)
    (hg : GammaHat d L) (hf : μ.ker ≤ ρ.toPerm.ker)
    (hq : (p.children a).points.length ≤ t)
    (rels : List G) (hr : listGroup rels = μ.ker)

def limitReply (r : Short D) (y : r.Reply) : r.Reply :=
  y.map fun z => ⟨z.generators.take (r.measure^8),z.rep⟩

theorem limitReply_eq (r : Short D) (y : r.Reply) (hy : r.Good y) : limitReply r y = y := by
  cases y with
  | none => rfl
  | some z => simp only [limitReply,Option.map_some,List.take_of_length_le (hy.2 z rfl)]

def step : Query (fun r : Packet F c w => r.val.Reply) (Answer G) :=
  match he : Star.allowed (p.grid a x u) (tops p a l) with
  | [] => .done none
  | z :: _ =>
    have hz : z ∈ Star.allowed (p.grid a x u) (tops p a l) := by
      rw [he]; exact List.mem_cons_self
    let r := h.issue R p a x u l hl hg hf hq z hz
    .ask r fun y => .done (h.finish R p a x u l hl hg hf hq rels z hz (limitReply r.val y))

variable (f : ∀ r : Packet F c w, r.val.Reply)

include hr in
theorem step_exact (hc : Rectangle (entries x)) (hv : Row.Rows μ.ker x)
    (ok : ∀ r ∈ (h.step R p a x u l hl hg hf hq rels).requests f, r.val.Good (f r)) :
    Exact ((h.step R p a x u l hl hg hf hq rels).run f)
      (p.table (entries x) a (σ.act a u)) := by
  unfold step at ok ⊢
  split at *
  · rename_i he
    exact (Star.failed p a x u l hl he).symm
  rename_i z rest he
  have hz : z ∈ Star.allowed (p.grid a x u) (tops p a l) := by
    rw [he]; exact List.mem_cons_self
  let r := h.issue R p a x u l hl hg hf hq z hz
  dsimp only [Query.run]
  rw [limitReply_eq r.val (f r) (ok r List.mem_cons_self)]
  exact h.finish_exact R p a x u l hl hg hf hq rels hr z hz (f r) hc hv
    (ok r List.mem_cons_self)

theorem step_trace :
    let Q := h.step R p a x u l hl hg hf hq rels
    Compact s (Q.run f) ∧ (Q.requests f).length ≤ 1 ∧
      ∀ r ∈ Q.requests f, r.val.sourceDegree ≤ N^3 := by
  unfold step
  split
  · exact ⟨fun _ e => by contradiction,Nat.zero_le _,fun _ e => False.elim (List.not_mem_nil e)⟩
  rename_i z rest he
  have hz : z ∈ Star.allowed (p.grid a x u) (tops p a l) := by
    rw [he]; exact List.mem_cons_self
  refine ⟨shrink_compact R _,le_rfl,?_⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact h.issue_degree R p a x u l hl hg hf hq z hz

end Room
end GI.LogSquared.Wide
