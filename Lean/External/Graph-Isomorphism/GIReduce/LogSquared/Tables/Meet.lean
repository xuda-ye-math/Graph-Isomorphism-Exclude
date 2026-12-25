module

public import GIReduce.LogSquared.Tables.Matrix

@[expose] public section

/-!
# One original-group intersection

The conversion is defined even on unstable cells. Add the denominator
to both operands and use stability only when proving correctness.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (hg : GammaHat d L) (rels : List G) (hr : listGroup rels = μ.ker)

def close (rels : List G) (x : GeneratorCoset G) : GeneratorCoset G :=
  ⟨x.generators ++ rels,x.rep⟩

theorem close_full (x : GeneratorCoset G) (h : listGroup rels = μ.ker) :
    μ.ker ≤ listGroup (close rels x).generators := by
  rw [close,listGroup_append,h]
  exact le_sup_right

include hr in
theorem close_exact (x : GeneratorCoset G) (hx : Stable μ.ker x.solutions) :
    (close rels x).solutions = x.solutions := by
  have h := (stable_iff μ.ker (some x)).mp hx x rfl
  rw [GeneratorCoset.solutions,close,listGroup_append,hr,sup_eq_left.mpr h]
  rfl

def common (x y : GeneratorCoset G) : Internal d :=
  R.internal μ rels hr hg (close rels x) (close rels y)
    (close_full rels x hr) (close_full rels y hr)

def internalChannel (d : ℕ) : Interface d where
  Index := Internal d
  response j := j.Reply
  good j := j.Good
  size B s j := j.Compact ∧ j.degree ≤ B*(s+1) ∧ j.measure ≤ (j.degree+2)^5
  mono hB h := ⟨h.1,h.2.1.trans (Nat.mul_le_mul_right _ hB),h.2.2⟩

namespace Direct
def meet : Answer G → Answer G → Solver (internalChannel d) (Answer G)
  | some x,some y =>
    let j := common R hg rels hr x y
    .ask j fun b => .done (shrink R (R.recover (clip j b)))
  | _,_ => .done none

variable (x y : Answer G) (f : Reply (internalChannel d))

theorem meet_budget (hb : 1 ≤ B) : Budget B s 1 f (meet R hg rels hr x y) := by
  cases x <;> cases y <;> try exact ⟨Nat.zero_le _,fun _ hj => False.elim (List.not_mem_nil hj)⟩
  rename_i x y
  refine ⟨le_rfl,?_⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  have hc : (common R hg rels hr x y).Compact := R.internal_compact _ _ _ _ _ _ _ _
  exact ⟨hc,(Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ hb),Internal.compressed_size _ hc⟩

theorem meet_size : Compact s ((meet R hg rels hr x y).run f) := by
  cases x <;> cases y <;> try exact fun _ he => by contradiction
  exact shrink_compact R _

theorem meet_exact (hx : Stable μ.ker (GeneratorCoset.interpret x).solutions)
    (hy : Stable μ.ker (GeneratorCoset.interpret y).solutions)
    (h : Valid f (meet R hg rels hr x y)) :
    Exact ((meet R hg rels hr x y).run f)
      ((GeneratorCoset.interpret x).solutions ∩ (GeneratorCoset.interpret y).solutions) := by
  cases x with
  | none => exact (Set.empty_inter _).symm
  | some x =>
    cases y with
    | none => exact (Set.inter_empty _).symm
    | some y =>
      let j := common R hg rels hr x y
      have he := h j List.mem_cons_self
      have hz := R.internal_recover μ rels hr hg _ _ (close_full rels x hr)
        (close_full rels y hr) (f j) he
      rw [close_exact rels hr x hx,close_exact rels hr y hy] at hz
      change Exact (shrink R (R.recover (clip j (f j)))) _
      rw [clip_eq j _ he]
      exact (shrink_exact R _).trans hz

end Direct

def directPort (B : ℕ) (μ : G →* L) (hg : GammaHat d L) : Port (internalChannel d) B μ where
  classBound := hg
  star := by
    intro X inst i k s n m R ρ σ p a c u l hl hw hf rels hr
    exact
      { query := run R p a c u l hl hg hf rels hr
        compact := result_size R p a c u l hl hg hf rels hr
        budget := by
          intro f _
          have ht := trace R p a c u l hl hg hf rels hr f
          refine ⟨ht.1,fun j hj => ?_⟩
          obtain ⟨hc,he,hm⟩ := ht.2 j hj
          exact ⟨hc,he.le.trans (Nat.mul_le_mul_right _ hw),hm⟩
        correct := fun f h => correct R p a c u l hl hg hf rels hr f h.1 h.2 }
  common := by
    intro X inst i k s R rels hr x y
    exact
      { query := Direct.meet R hg rels hr x y
        compact := Direct.meet_size R hg rels hr x y
        budget := Direct.meet_budget R hg rels hr x y
        correct := fun f h => Direct.meet_exact R hg rels hr x y f h.1 h.2 }

section
variable {I : Interface d} (P : Port I B μ) (x y : Answer G) (f : Reply I)

def meet := (P.common (MonoidHom.id G) R rels hr x y).query

theorem meet_budget (hb : 1 ≤ B) : Budget B s 1 f (meet R rels hr P x y) :=
  (P.common (MonoidHom.id G) R rels hr x y).budget f hb

theorem meet_size : Compact s ((meet R rels hr P x y).run f) :=
  (P.common (MonoidHom.id G) R rels hr x y).compact f

theorem meet_exact (hx : Stable μ.ker (GeneratorCoset.interpret x).solutions)
    (hy : Stable μ.ker (GeneratorCoset.interpret y).solutions)
    (h : Valid f (meet R rels hr P x y)) :
    Exact ((meet R rels hr P x y).run f)
      ((GeneratorCoset.interpret x).solutions ∩ (GeneratorCoset.interpret y).solutions) :=
  (P.common (MonoidHom.id G) R rels hr x y).correct f ⟨hx,hy⟩ h

end
end GI.LogSquared.Star
