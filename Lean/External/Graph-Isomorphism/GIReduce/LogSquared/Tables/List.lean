module

public import GIReduce.LogSquared.Tables.Interface

@[expose] public section

/-!
# Obtaining the list on each star

The degree bound B on a star is separate from the order bound V.
Only the latter can involve the cost of listing a large simple group.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

structure Limits (B V : ℕ) (p : Layer ρ σ) : Prop where
  width (a : Fin m) : (p.children a).points.length ≤ B
  order (a : Fin m) : Nat.card (p.children a).action.toPerm.range ≤ V

variable (p : Layer ρ σ) (h : Limits B V p) (a : Fin m)

def scan (V : ℕ) := Image.list (p.children a).action (Layer.stabilizerList R σ a) V

include h in
theorem success : (scan R p a V).isSome :=
  Option.isSome_iff_exists.mpr (Image.complete _ _ (h.order a))

def list := (scan R p a V).get (success R p h a)

theorem listed : (list R p h a).length ≤ V ∧ Image.Covers (p.children a).action (list R p h a) :=
  Image.covers _ _ (Layer.stabilizerList_exact R a) (Option.some_get (success R p h a)).symm

variable (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n) (b : Fin m)

def entry (u : G) :=
  hg.star (MonoidHom.id G) R p a c u _ (listed R p h a).2 (h.width a) hf rels hr

def pair : Solver I (Answer G) :=
  match transporter R σ a b with
  | none => .done none
  | some w => (entry R hg rels hr p h a hf c w.rep).query

variable (f : Reply I)

theorem pair_budget : Budget B s 1 f (pair R hg rels hr p h a hf c b) := by
  unfold pair
  split
  · exact ⟨Nat.zero_le _,fun _ hj => False.elim (List.not_mem_nil hj)⟩
  exact (entry R hg rels hr p h a hf c _).budget f ((p.positive a).trans (h.width a))

theorem pair_size : Compact s ((pair R hg rels hr p h a hf c b).run f) := by
  unfold pair
  split
  · exact fun _ he => by contradiction
  exact (entry R hg rels hr p h a hf c _).compact f

theorem pair_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (hx : Valid f (pair R hg rels hr p h a hf c b)) :
    Exact ((pair R hg rels hr p h a hf c b).run f) (p.table (entries c) a b) := by
  revert hx
  unfold pair
  split
  · exact fun _ => (p.unreachable R a b c ‹_›).symm
  rename_i w hw
  intro hx
  have he := (entry R hg rels hr p h a hf c w.rep).correct f ⟨hc,hv⟩ hx
  exact Eq.trans he (congrArg (p.table (entries c) a) (Layer.moves R a b hw))

end GI.LogSquared.Star
