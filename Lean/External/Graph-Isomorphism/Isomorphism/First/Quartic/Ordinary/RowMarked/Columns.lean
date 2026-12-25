module

public import Isomorphism.First.Quartic.Ordinary.RowMarked.Restricted
public import GIMachine.Quartic.Aligned.Common.Decoder

@[expose] public section

/-!
# The two columns of a marked matching request

Both images come from the same ordered stabilizer list. The pair
acts by a disjoint union of the two permutation domains. No enumeration
of either image group is required.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a : α → ℕ}
    {G Q B : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}

theorem pairEq {G : Type} [Group G] {m n : ℕ} (u : G →* Perm m)
    (v : G →* Perm n) (g : G) :
    Linked.Input.MovingRows.pair u v g = Factor.encodeColumn m n (u g,v g) :=
  Aligned.Common.Decoder.sum_eq (u g,v g)

theorem pairList (u : ∀ b, G b →* Perm (m b)) (v : ∀ b, G b →* Perm (n b))
    (l : ∀ b, List (G b)) (hm : Num Γ m) (hn : Num Γ n)
    (hu : PermList Γ (fun b => (l b).map (u b))) (hv : PermList Γ (fun b => (l b).map (v b))) :
    PermList Γ (fun b => (l b).map (Linked.Input.MovingRows.pair (u b) (v b))) := by
  apply Atom.Pointwise.join_list l (fun b => u b)
    (fun b => Linked.Input.MovingRows.pair (u b) (v b)) (fun b => v b) hm hn hu hv
  · intro b g i
    rw [pairEq,Factor.left]
  intro b g j
  rw [pairEq,Factor.right]

variable {i : ∀ b, Fin (k b)}
    {D : ∀ b, (t b).Probe (i b) (a b) (B b)}

structure Probe (Γ : Context α) (t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b))
    (i : ∀ b, Fin (k b)) (D : ∀ b, (t b).Probe (i b) (a b) (B b)) : Prop where
  data : Data Γ t
  index : Num Γ (fun b => (i b).val)
  topSize : Num Γ (fun b => (D b).b)
  localSize : Num Γ (fun b => (D b).r)
  ordinary : PermList Γ (fun b => ((t b).subgroupGens (i b)).map (D b).ordinary)
  small : PermList Γ (fun b => ((t b).subgroupGens (i b)).map (D b).localAction)

namespace Probe

variable (h : Probe Γ t i D)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Probe Δ (fun b => t (e b)) (fun b => i (e b)) (fun b => D (e b)) :=
  ⟨h.data.pull e r he,h.index.pull e r he,h.topSize.pull e r he,h.localSize.pull e r he,
    Word.pull h.ordinary e r he,Word.pull h.small e r he⟩

theorem problem (g : ∀ b, G b) (hg : Scan.Table Γ (fun b => (t b).cover (g b))) :
    Match.Known Γ (fun b => (D b).problem (g b)) := by
  refine ⟨h.data.degree,h.topSize.add h.localSize,h.data.pointCount,
    h.data.subgroupGens i h.index,
    pairList (fun b => (D b).ordinary) (fun b => (D b).localAction)
      (fun b => (t b).subgroupGens (i b)) h.topSize h.localSize h.ordinary h.small,
    h.data.focusedList i h.index,?_,?_,h.data.masked i h.index,?_⟩
  · apply Word.congr (Scan.Table.identity h.data.degree)
    intro b
    simp only [Linked.Input.Probe.problem,map_one]
  · apply Word.congr (Scan.Table.identity (h.topSize.add h.localSize))
    intro b
    simp only [Linked.Input.Probe.problem,map_one]
  apply (h.data.shifted i h.index g hg).congr
  intro b
  congr 1
  funext y
  simp only [Matching.Problem.shifted,Linked.Input.Probe.problem,RightAction.act_one]

end Probe
end GI.RAM.Quartic.Focus

