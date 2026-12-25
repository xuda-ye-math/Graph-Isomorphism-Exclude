module

public import Isomorphism.First.Quartic.Ordinary.Order.Threshold
public import Isomorphism.First.Quartic.First.Linear.Engine.Payload
public import GIMachine.Quartic.Binary.Product

@[expose] public section

/-!
# Subgroup indices in a visible permutation cover

The same two binary products suffice for both a layer width test
and its ceiling logarithm. Enlarging the denominator only changes
which generator list is read as the lower subgroup.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Order

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.Quartic.Binary
  GI.Faithful
open GI.RAM.First.Quartic.Inflation.Plan (view view_act)

variable {α : Type} {Γ : Context α}

theorem binary_order (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act)) :
    Word Γ (fun a => code ((v a).D.order (s a))) := by
  have hl : Num Γ (fun a => (v a).D.points.length) :=
    hn.congr fun a => ((v a).D.length.trans (v a).size).symm
  apply (GI.RAM.Quartic.Binary.prod (fun a => factor (v a) (s a)) hl (factor_num v s hn hs)).congr
  exact fun a => congrArg GI.RAM.Quartic.Binary.code (factor_order _ _)

variable {d : α → ℕ} (J : ∀ a, TopBase (d a))

theorem visible (s : ∀ a, List (J a).cover.group) (hn : Num Γ (fun a => (J a).degree))
    (hs : Image.PermList Γ (fun a => (s a).map (J a).cover.group.subtype)) :
    Word Γ (fun a => code ((J a).domain.order (s a))) := by
  apply binary_order (fun a => view (J a)) s hn
  apply Word.congr hs
  intro a
  exact congrArg (fun f : (J a).cover.group →* Perm (J a).degree =>
    (Codec.permutation (J a).degree).list.put ((s a).map f)) (view_act (J a)).symm

theorem top (hn : Num Γ (fun a => (J a).degree))
    (hg : Image.PermList Γ (fun a => (J a).cover.generators.map (J a).cover.group.subtype))
    (hr : Image.PermList Γ (fun a => (J a).cover.relations.map (J a).cover.group.subtype)) :
    Num Γ (fun a => Nat.clog 2 (J a).order) := by
  apply threshold (fun a => view (J a)) (fun a => (J a).cover.relations)
    (fun a => (J a).cover.generators) hn _
    (visible J _ hn hr) (visible J _ hn hg)
  intro a
  exact show listGroup (J a).cover.relations ≤ listGroup (J a).cover.generators from
    le_top.trans (J a).cover.generated.ge

theorem top_test (hn : Num Γ (fun a => (J a).degree))
    (hg : Image.PermList Γ (fun a => (J a).cover.generators.map (J a).cover.group.subtype))
    (hr : Image.PermList Γ (fun a => (J a).cover.relations.map (J a).cover.group.subtype))
    {c : α → ℕ} (hc : Num Γ c) :
    Num Γ (fun a => Image.bit ((J a).order ≤ c a)) := by
  apply scaled (fun a => view (J a)) (fun a => (J a).cover.relations)
    (fun a => (J a).cover.generators) _
    (GI.RAM.Quartic.Binary.scale hc (visible J _ hn hr)) (visible J _ hn hg)
  intro a
  exact show listGroup (J a).cover.relations ≤ listGroup (J a).cover.generators from
    le_top.trans (J a).cover.generated.ge

variable {x : α → Sample} {B U : ∀ i, (x i).Slice}

theorem width (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U)
    (h : ∀ i, (B i).group ≤ (U i).group) :
    Num Γ (fun i => Nat.clog 2 ((B i).width (U i))) ∧
      Num Γ (fun i => Image.bit ((B i).width (U i) ≤ ((x i).threshold phase))) := by
  let K := fun i => (x i).t.J
  let v := fun i => view (K i)
  let b := fun i => (B i).gens
  let s := fun i => (U i).gens
  have hg (i) : listGroup (b i) ≤ listGroup (s i) := by
    dsimp only [b,s]
    rw [(B i).generated,(U i).generated]
    exact h i
  have hlo := visible K b hx.n hb
  have hhi := visible K s hx.n hu
  exact ⟨threshold v b s hx.n hg hlo hhi,
    scaled v b s hg (GI.RAM.Quartic.Binary.scale hx.cap hlo) hhi⟩

theorem logOrder (hx : Given Γ x phase) (hb : At Γ x B)
    (h : ∀ i, (x i).j.cover.denominator ≤ (B i).group) :
    Num Γ (fun i => Nat.clog 2 ((B i).enlarge (h i)).order) :=
  top (fun i => (B i).enlarge (h i)) hx.n hx.generators hb

end GI.Quartic.Large.Linear.Engine.Order
