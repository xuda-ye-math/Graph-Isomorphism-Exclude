module

public import GIMachine.First.Atom.Pointwise.Select
public import GIMachine.First.Atom.View

@[expose] public section

/-!
# Exact ordered filtering for a tentative stabilizer chain

A forward permutation and its inverse have the same fixed points.
This lets the table procedure use the visible forward entries even
though the logical action reads the inverse permutation.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula

theorem fixed_iff (v : View) (x : v.X) (g : v.G) :
    Scan.value (v.act g) (v.e x).val = (v.e x).val ↔ v.D.ρ.act x g = x := by
  rw [Scan.value_eq, Fin.val_inj, v.agrees, v.e.injective.eq_iff,
    ← RightAction.inv_toPerm_apply]
  exact (Equiv.symm_apply_eq _).trans eq_comm |>.symm

theorem fixMany_filter (v : View) (xs : List v.X) (s : List v.G) :
    Sift.fixMany v.D.ρ xs s = s.filter (fun g => decide (∀ x ∈ xs, v.D.ρ.act x g = x)) := by
  induction xs generalizing s with
  | nil => simp [Sift.fixMany]
  | cons x xs ih =>
    rw [Sift.fixMany, ih, Sift.fixing, List.filter_filter]
    simp [Bool.and_comm]

theorem filter_eq (v : View) (xs : List v.X) (s : List v.G) :
    (s.map v.act).filter (fun g => decide (misses (xs.map fun x => (v.e x).val) g = 0)) =
      (Sift.fixMany v.D.ρ xs s).map v.act := by
  rw [fixMany_filter, List.filter_map]
  simp only [Function.comp_def, misses_zero, List.forall_mem_map, fixed_iff]

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)

theorem fixMany (xs : ∀ a, List (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val))) :
    Image.PermList Γ (fun a => (Sift.fixMany (v a).D.ρ (xs a) (s a)).map (v a).act) := by
  exact Word.congr (selectFixed hn hs hx) (fun a =>
    congrArg (Codec.permutation _).list.put (filter_eq (v a) (xs a) (s a)))

theorem fixing (x : ∀ a, (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    Image.PermList Γ (fun a => (Sift.fixing (v a).D.ρ (x a) (s a)).map (v a).act) := by
  apply fixMany v s (fun a => [x a]) hn hs
  apply ((Num.const Γ 1).put.append hx.put).congr
  intro a
  change _ = Codec.nat.put 1 ++ (Codec.nat.put ((v a).e (x a)).val ++ [])
  rw [List.append_nil]

end GI.RAM.First.Atom.Pointwise
