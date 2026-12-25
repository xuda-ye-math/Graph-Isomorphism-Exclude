module

public import GIReduce.Abelian.Preliminary.Cover.Selection
public import GIReduce.Abelian.Preliminary.Cover.Assemble
public import GITheory.Abelian.Preliminary.ActionKernel

@[expose] public section

/-!
# Center and centralizer lists for the direct controller

Only the two local lists in the original kernel domain are needed.
The assembly theorem derives all three chart denominators. The
residual list is computed by the invariant test.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q]
    {n : ℕ} (C : Chart H Q I n)

structure Lists where
  center : I → List C.top.ker
  centralizer : I → List C.top.ker

variable [DecidableEq I] (s : C.Lists)

def Lists.action := C.combine s.centralizer

def Lists.centers := C.combine s.center

variable {G : Type*} [Group G] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {C} (h : C.Valid q π e)

structure Lists.Correct (s : C.Lists) : Prop where
  center : ∀ i (E : Subgroup (K i)) [E.Normal], Heavy.Accept E →
    listGroup (s.center i) = ((Subgroup.center E).map E.subtype).comap (h.entry i)
  centralizer : ∀ i (E : Subgroup (K i)) [E.Normal], Heavy.Accept E →
    listGroup (s.centralizer i) = (Subgroup.centralizer (E : Set (K i))).comap (h.entry i)

variable [Finite I] {s : C.Lists} (hs : s.Correct h)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))
include hs ha

theorem Lists.Correct.centers_eq :
    listGroup (s.centers C) = (product π e (Direct.centers E)).comap q :=
  h.combine_eq _ (fun i => hs.center i _ (ha i))

theorem Lists.Correct.action_eq [(product π e E).Normal] :
    listGroup (s.action C) = (joint π e E).ker.comap q := by
  rw [joint_product]
  exact h.combine_eq _ (fun i => hs.centralizer i _ (ha i))

variable [DecidableEq H]

theorem Lists.Correct.selected_spec (m : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (r : Request H) (M : Lifts C.top r.left) (hn : r.Normalized q π e) :
    Spec r q (product π e (Direct.centers E))
      (script r C.top M C.clip (s.action C) C.residual (s.centers C) C.view C.rows) := by
  have := m.accepted ha
  have := m.centers ha
  exact script_spec r C.top M C.clip _ _ _ C.view C.rows q π e h.top h.clip E m ha
    h.onto C.complete (hs.action_eq h E ha) equiv hn (h.residual_eq ha) (hs.centers_eq h E ha)

end GI.Abelian.Preliminary.Cover.Chart
