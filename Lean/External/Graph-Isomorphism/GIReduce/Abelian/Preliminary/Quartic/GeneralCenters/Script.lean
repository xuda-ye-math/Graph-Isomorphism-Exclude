module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Test
public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Controller

@[expose] public section

/-!
# A split dialogue on the original admissible rows

Matching compares the simultaneous actions on the top and on all
heavy factors. Comparing the two quotient images then leaves only
central discrepancies. No condition on projections of the left
input into the rows is used.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Faithful GI.Service Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} [DecidableEq I] (C : Cover.Chart H Q I n)
    (q : H →* G) (π : G →* Q) (B : List H) (z : Test H) (gate : Prop)

def first : Test H := Cover.question (C.computed.action C) z.left z.right

def script := Split.dialogue C.top (C.computed.action C) C.residual B H.subtype
  H.subtype_injective z.left z.right

def good (s : Step H) (a : s.Reply) := gate → Stage.Good q (C.denotedCenter q) s a

def guard : Step H → Prop
  | .matching u => u = first C z
  | .ordinary y => Ready q π.ker C.residual y
  | .centers _ => True

theorem schedule (s : ∀ r : Step H, r.Reply) :
    Stage.Schedule ((script C B z).requests s) ∧ (script C B z).localCost s = 0 :=
  Split.schedule _ _ _ _ _ _ _ _ _

omit [DecidableEq I] in
private theorem only_first {x y : Test H} {l : List (Step H)}
    (hs : Stage.Schedule (.matching x :: l)) (hy : .matching y ∈ .matching x :: l) :
    y = x := by
  cases hs <;> simpa using hy

variable {C q π} {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] [Fintype I]
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e) (hs : C.selected = true)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (hb : listGroup B = ⊤)

include h hs equiv hb

theorem inside (s : ∀ r : Step H, r.Reply) :
    ∀ r ∈ (script C B z).requests s, guard C q π z r := by
  intro r hr
  cases r with
  | matching u =>
    have hsc := (schedule C B z s).1
    rw [script,Split.dialogue,Query.requests] at hsc hr
    exact only_first hsc hr
  | ordinary y =>
    obtain ⟨E,_,ha⟩ := h.accepted hs equiv
    have hL : listGroup C.residual ≤ C.top.ker := by
      rw [h.residual_eq ha,h.top,← MonoidHom.comap_ker]
      exact comap_mono (product_le _ _ _)
    exact ready q C C.residual y π h.top _ B hL hb z s hr
  | centers _ => trivial

theorem exact (moves : Moves π e)
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (s : ∀ r : Step H, r.Reply)
    (ok : ∀ r ∈ (script C B z).requests s, good C q gate r (s r))
    (hg : gate) : z.Correct ((script C B z).run s) := by
  obtain ⟨E,_,ha⟩ := h.accepted hs equiv
  have := moves.accepted ha
  have := moves.centers ha
  let f := (joint π e E).comp q
  let g := (residualMap π e E).comp q
  let u := (residualMap π e (Direct.centers E)).comp q
  have hf : Presents q f (joint π e E) := fun _ _ => Iff.rfl
  have hg' : Presents q g (residualMap π e E) := fun _ _ => Iff.rfl
  have hu : Resolves q u (C.denotedCenter q) := by
    intro x y
    change residualMap π e (Direct.centers E) (q x) =
      residualMap π e (Direct.centers E) (q y) ↔ _
    rw [quotient_agree,residualMap,QuotientGroup.ker_mk',h.center_eq hs ha]
  have hL : listGroup C.residual = g.ker := by
    rw [(presents_iff q g _).mp hg',residualMap,QuotientGroup.ker_mk']
    exact h.residual_eq ha
  have hN : listGroup (C.computed.action C) = f.ker := by
    rw [(presents_iff q f _).mp hf]
    exact h.computed_correct.action_eq h E ha
  have hθ : ∀ x y, f x = f y → C.top x = C.top y := by
    rw [h.top]
    exact fun _ _ he => congrArg Prod.fst he
  have sep : Aggregate.Separates f g u := by
    rw [h.center_eq hs ha] at hu
    exact Aggregate.separates f g u q hf hg' hu
  exact correct q u _ z.left z.right (h.denominator ▸ full hg) s hu f g
    (C.computed.action C) C.residual B H.subtype H.subtype_injective hL hb sep
    C.top hN hθ (fun r hr => ok r hr hg)

end GI.Abelian.Preliminary.GeneralCenters
