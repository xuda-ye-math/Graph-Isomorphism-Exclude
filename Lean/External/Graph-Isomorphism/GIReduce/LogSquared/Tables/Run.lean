module

public import GIReduce.LogSquared.Tables.Call

@[expose] public section

/-!
# Matching an entire star with at most one recursive occurrence

These statements count occurrences and bound the transmitted packet.
They do not price local operations. The reply guard bounds the decoder
even on arbitrary traces and is the identity on correct replies.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells G n) (u : G) (l : List (σ.stabilizer a))
    (hl : Image.Covers (p.children a).action l)
    {d : ℕ} (hg : GammaHat d L) (hf : μ.ker ≤ ρ.toPerm.ker)
    (rels : List G) (hr : listGroup rels = μ.ker)

def clip (j : Internal d) (b : j.Reply) : j.Reply :=
  b.map fun x => ⟨x.generators.take (j.degree^2),x.rep⟩

theorem clip_eq (j : Internal d) (b : j.Reply) (hb : j.Good b) : clip j b = b := by
  cases b with
  | none => rfl
  | some x => simp only [clip,Option.map_some,List.take_of_length_le (hb.2 x rfl)]

def run : Query (fun j : Internal d => j.Reply) (Answer G) :=
  match he : allowed (p.grid a c u) (tops p a l) with
  | [] => .done none
  | z :: _ =>
    have hz : z ∈ allowed (p.grid a c u) (tops p a l) := by rw [he]; exact List.mem_cons_self
    let j := job R p a c u l hl hg hf rels hr z hz
    .ask j fun b => .done (answer R p a c u l hl hg hf rels hr z hz (clip j b))

variable (f : ∀ j : Internal d, j.Reply)

theorem correct (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : ∀ j ∈ (run R p a c u l hl hg hf rels hr).requests f, j.Good (f j)) :
    Exact ((run R p a c u l hl hg hf rels hr).run f) (p.table (entries c) a (σ.act a u)) := by
  unfold run at h ⊢
  split at *
  · rename_i he
    exact (failed p a c u l hl he).symm
  rename_i z rest he
  have hz : z ∈ allowed (p.grid a c u) (tops p a l) := by rw [he]; exact List.mem_cons_self
  have hb := h (job R p a c u l hl hg hf rels hr z hz) List.mem_cons_self
  dsimp only [Query.run]
  rw [clip_eq _ _ hb]
  exact answer_exact R p a c u l hl hg hf rels hr z hz hc hv _ hb

theorem result_size : Compact s ((run R p a c u l hl hg hf rels hr).run f) := by
  unfold run
  split
  · exact fun _ he => by contradiction
  exact shrink_compact R _

theorem trace :
    ((run R p a c u l hl hg hf rels hr).requests f).length ≤ 1 ∧
    ∀ j ∈ (run R p a c u l hl hg hf rels hr).requests f,
      j.Compact ∧ j.degree = (p.children a).points.length * (s+1) ∧
      j.measure ≤ (j.degree+2)^5 := by
  unfold run
  split
  · exact ⟨Nat.zero_le _,fun j hj => False.elim (List.not_mem_nil hj)⟩
  rename_i z rest he
  have hz : z ∈ allowed (p.grid a c u) (tops p a l) := by rw [he]; exact List.mem_cons_self
  refine ⟨le_rfl,?_⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  have h : (job R p a c u l hl hg hf rels hr z hz).Compact :=
    compact _ R _ (covers p a c u l hl) μ rels hr hg (Row.child_class p a hg hf)
      _ _ (left_inside p a c u l hl z hz) (right_inside R p a u)
  exact ⟨h,by rw [Nat.mul_succ,Nat.add_comm]; rfl,Internal.compressed_size _ h⟩

end GI.LogSquared.Star
