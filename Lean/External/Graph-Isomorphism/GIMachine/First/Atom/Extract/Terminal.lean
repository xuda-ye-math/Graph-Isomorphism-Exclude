module

public import GIMachine.First.Atom.Extract.Task
public import GIMachine.First.Atom.Prime.Result
public import GIMachine.First.Atom.Probe.Lists

@[expose] public section

/-!
# Terminal choices on a numbered faithful domain

The first nonidentity generator is chosen before taking a power.
Injectivity preserves both this first match and the exact element
order, including the cofactor used at an abelian terminal piece.
-/

namespace GI.RAM.First.Atom

open GI.Service Formula Image

theorem nonidentity_eq {G : Type} [Group G] [DecidableEq G] (s : List G)
    (h : listGroup s ≠ ⊥) :
    (s.find? fun g => decide (g ≠ 1)) = some (nonidentity s h).val := by
  unfold nonidentity
  refine pick_find s (fun g => g ≠ 1) ?_
  by_contra! he
  exact h ((Service.trivial_iff s).mp (by simpa [Service.trivial] using he))

theorem nontrivial_test (v : View) (g : v.G) :
    (if Scan.distance (v.act g) 1 = 0 then 0 else 1) = bit (decide (g ≠ 1) = true) := by
  simp only [Scan.distance_eq,map_eq_one_iff v.act v.faithful,decide_eq_true_eq]
  split
  · exact (bit_false (not_not.mpr ‹_›)).symm
  · exact (bit_true ‹_›).symm

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)

theorem nonidentity_word (h : ∀ a, listGroup (s a) ≠ ⊥)
    (hn : Num Γ (fun a => (v a).n)) (hs : PermList Γ (fun a => (s a).map (v a).act)) :
    Scan.Table Γ (fun a => (v a).act (nonidentity (s a) (h a)).val) := by
  have m := hn.liftFin (fun a => (s a).length)
  have d := (Probe.read v s hn hs).distance_num (Scan.Table.identity m) m
  have p := (d.iteEq (Num.const _ 0) (Num.const _ 0) (Num.const _ 1)).congr
    (fun z => nontrivial_test (v z.1) ((s z.1).get z.2))
  have b := Probe.find v s (fun _ g => decide (g ≠ 1)) hn hs p
  apply b.data.congr
  intro a
  rw [nonidentity_eq (s a) (h a)]
  simp

theorem primary_word (g : ∀ a, (v a).G) (hne : ∀ a, g a ≠ 1)
    (hn : Num Γ (fun a => (v a).n)) (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Scan.Table Γ (fun a => (v a).act ((v a).D.primeOrder (g a) (hne a)).val) := by
  apply Word.congr (Prime.result hn hg)
  intro a
  dsimp only
  rw [primeOrder_eq,map_pow,orderOf_injective _ (v a).faithful]

theorem abelianAtom_word [∀ a, Nontrivial (v a).G] [∀ a, IsMulCommutative (v a).G]
    (hs : ∀ a, listGroup (s a) = ⊤) (hn : Num Γ (fun a => (v a).n))
    (h : PermList Γ (fun a => (s a).map (v a).act)) :
    Scan.Table Γ (fun a => (v a).act ((v a).D.abelianAtom (s a) (hs a)).val) := by
  let g := fun a => nonidentity (s a) (hs a ▸ top_ne_bot)
  exact primary_word v (fun a => (g a).val) (fun a => (g a).property) hn
    (nonidentity_word v s (fun a => hs a ▸ top_ne_bot) hn h)

namespace Extract.Task

variable (t : α → Task) (hn : Num Γ (fun a => (t a).v.n))
    (hw : Word Γ (fun a => (t a).word))

include hn hw

theorem chosen_word : Scan.Table Γ (fun a => (t a).v.act (t a).chosen.val) :=
  nonidentity_word (fun a => (t a).v) (fun a => (t a).gens)
    (fun a => (t a).generates ▸ top_ne_bot) hn hw

theorem primary_result : Word Γ (fun a => (t a).serialize (t a).primary.val) :=
  primary_word (fun a => (t a).v) (fun a => (t a).chosen.val)
    (fun a => (t a).chosen.property) hn (chosen_word t hn hw)

end Extract.Task

end GI.RAM.First.Atom
