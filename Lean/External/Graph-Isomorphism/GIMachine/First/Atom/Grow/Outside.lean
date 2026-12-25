module

public import GIMachine.First.Atom.Probe.Lists

@[expose] public section

/-!
# Finding the first generator outside a specified subgroup

Membership and order of the candidates are preserved by the faithful
numbering. A failed scan is encoded by an empty counted list.
-/

noncomputable section

namespace GI.RAM.First.Atom.Grow

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View) (s t : ∀ a, List (v a).G)

theorem outside (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (t a).map (v a).act)) :
    PermList Γ (fun a => ((v a).D.outside (s a) (t a)).toList.map (v a).act) := by
  apply Probe.find v s (fun a g => !(v a).D.member (t a) g) hn hs
  let k := fun a => (s a).length
  have mem := (ht.liftFin k).member (Probe.read v s hn hs) (hn.liftFin k)
  apply (mem.iteEq (Num.const _ 1) (Num.const _ 0) (Num.const _ 1)).congr
  intro z
  rw [listGroup_map, Subgroup.mem_map_iff_mem (v z.1).faithful,
    ← (v z.1).D.member_iff]
  cases (v z.1).D.member (t z.1) ((s z.1).get z.2) <;> simp [bit]

end GI.RAM.First.Atom.Grow
