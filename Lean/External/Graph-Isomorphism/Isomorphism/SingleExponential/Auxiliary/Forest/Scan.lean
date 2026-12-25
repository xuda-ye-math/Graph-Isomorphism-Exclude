module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Wire
public import GIReduce.Auxiliary.SingleExponential.Forest.Refine

@[expose] public section

/-!
# Scanning the visible forest

All local tests use the supplied numbered action. Triviality and
activity are tested by subgroup inclusion against the empty list,
without an enumeration of the group.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire

variable {α β : Type} {Γ : Context α} {Δ : Context β}

theorem either {P Q : α → Prop} (h : Num Γ (fun i => bit (P i)))
    (k : Num Γ (fun i => bit (Q i))) : Num Γ (fun i => bit (P i ∨ Q i)) :=
  (bit_not (bit_and (bit_not h) (bit_not k))).congr fun _ => by rw [← not_or,not_not]

theorem le {m n : α → ℕ} (hm : Num Γ m) (hn : Num Γ n) :
    Num Γ (fun i => bit (m i ≤ n i)) :=
  (bit_isZero (hm.sub hn)).congr fun _ => by rw [Nat.sub_eq_zero_iff_le]

section List

variable {X : α → Type} {f : ∀ i, X i → Bits} {l : ∀ i, List (X i)}

theorem someEntry {p : ∀ i, X i → Prop} (hl : Num Γ (fun i => (l i).length))
    (hp : Num (Γ.bindFin fun i => (l i).length) (fun z => bit (p z.1 ((l z.1).get z.2)))) :
    Num Γ (fun i => bit (∃ a ∈ l i, p i a)) :=
  (bit_exists (q := fun i j => p i ((l i).get j)) hl hp).congr fun _ =>
    congrArg bit (propext List.exists_mem_iff_get.symm)

theorem nonempty (hl : Archive.Visible Γ f l) :
    Num Γ (fun i => bit (l i ≠ [])) :=
  (bit_not (bit_isZero (Archive.Visible.count hl))).congr fun _ => by rw [List.length_eq_zero_iff]

theorem head (hl : Archive.Visible Γ f l) (h : ∀ i, l i ≠ []) :
    Word Γ (fun i => f i ((l i).head (h i))) := by
  apply (Archive.Visible.get hl (fun i => ⟨0,List.length_pos_iff.mpr (h i)⟩) (Num.const _ 0)).congr
  intro i
  rw [List.get_eq_getElem,List.head_eq_getElem]

end List

variable {q : α → Instance} {x : ∀ i, Frame history (q i)}

theorem bot {n : α → ℕ} {l : ∀ i, List (GI.Faithful.Perm (n i))}
    (hl : PermList Γ l) (hn : Num Γ n) : Num Γ (fun i => bit (listGroup (l i) = ⊥)) := by
  apply (hl.included (PermList.empty n) hn).congr
  intro i
  simp [listGroup]

structure Input (Γ : Context α) {q : α → Instance} (x : ∀ i, Frame history (q i)) : Prop where
  degree : Num Γ (fun i => (q i).degree)
  budget : Num Γ (fun i => 2 ^ (q i).degree)
  forest : Word Γ (fun i => encode (q i) (tree (x i)))
  generators : PermList Γ (fun i => (x i).l.map (action (q i)))

namespace Input

variable (v : Input Γ x)
include v

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ a i, Δ.val (k a) i = Γ.val a (e i)) :
    Input Δ (fun i => x (e i)) :=
  ⟨v.degree.pull e k he,v.budget.pull e k he,v.forest.pull e k he,
    Word.pull v.generators e k he⟩

theorem liftFin (n : α → ℕ) : Input (Γ.bindFin n) (fun z => x z.1) :=
  v.pull Sigma.fst some (fun _ _ => rfl)

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => x (e i)) :=
  v.pull e id (fun _ _ => rfl)

theorem trivial : Num Γ (fun i => bit (group (x i) = ⊥)) := by
  apply (bot v.generators v.degree).congr
  intro i
  rw [listGroup_map,(x i).top,Subgroup.map_eq_bot_iff_of_injective _ (faithful _),group,
    Subgroup.map_eq_bot_iff_of_injective _ (q i).D.inj]

theorem nodes : Cover.Roster Γ (fun i => board (q i))
    (fun i => TreeOrder.nodes (q i) (tree (x i))) :=
  read q _ v.forest

theorem active (u : ∀ i, Finset (q i).X) (h : Cover.Shown Γ (fun i => board (q i)) u) :
    Num Γ (fun i => bit (u i ∈ (tree (x i)).active (group (x i)))) := by
  have hg := images q u h x v.budget v.generators v.forest
  have hc := children q _ u v.forest h
  have hm := contains q _ v.forest u h
  apply (bit_and hm (bit_not (bot hg (Archive.Visible.count hc)))).congr
  intro i
  rw [TreeOrder.images_top,Subgroup.map_eq_bot_iff_of_injective _
    (TreeOrder.labels _ _ _).permCongrHom.injective,Tree.mem_active]

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
