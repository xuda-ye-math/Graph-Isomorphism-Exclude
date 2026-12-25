module

public import GIMachine.Quartic.Solvable.Blocks.Interface
public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# The orbit of the first label

A disjoint sum of the original faithful base with the label action retains
all generator identities.  The orbit program returns the same ordered
representatives used by the abstract cut, including in the presence of
a nontrivial kernel on labels.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

open Atom.Pointwise

namespace Labels

variable (L : Labels)

abbrev augmented := joined L.F.view L.ρ L.e

abbrev start : L.augmented.X := Sum.inr L.first

abbrev reps := Sift.orbitReps L.ρ L.first L.F.N.gens

abbrev orbit := L.F.N.orbitList L.stable L.first

theorem size : Fintype.card (Label L.B) = L.k :=
  (Fintype.card_congr L.e).trans (Fintype.card_fin _)

theorem first_zero : (L.e L.first).val = 0 := by
  have hn : L.xs ≠ [] := labels_nonempty L.xs L.full Fintype.one_lt_card
  have h0 : 0 < (L.xs.map L.e).length := by
    rw [List.length_map]
    exact List.length_pos_iff.mpr hn
  have he : ((L.xs.map L.e)[0]'h0).val = 0 := by
    simp only [L.order,List.getElem_finRange,Fin.val_cast]
  rw [List.getElem_map] at he
  rw [first,List.head_eq_getElem]
  exact he

theorem start_val : (L.augmented.e L.start).val = L.F.n := by
  change ((joined L.F.view L.ρ L.e).e (.inr L.first)).val = _
  rw [number_right,Fin.val_natAdd,L.first_zero,Nat.add_zero]

theorem probe_val (g : L.F.N.G) :
    (L.augmented.e (L.augmented.D.ρ.act L.start g)).val =
      L.F.n + (L.e (L.ρ.act L.first g)).val := by
  change ((joined L.F.view L.ρ L.e).e ((L.F.N.π.sum L.ρ).act (.inr L.first) g)).val = _
  rw [RightAction.sum_inr,number_right,Fin.val_natAdd]

theorem test_size : L.test ↔ L.reps.length = L.k := by
  let r := Sift.reached L.ρ L.first L.F.N.gens (Fintype.card (Label L.B))
  have he : r.card = L.reps.length := Sift.reached_card _ _ _ _
  have hf : r = Finset.univ ↔ ∀ x, x ∈ L.orbit := by
    rw [Finset.eq_univ_iff_forall]
    exact forall_congr' (fun _ => List.mem_toFinset)
  rw [← he,← L.size,Finset.card_eq_iff_eq_univ,hf]
  simp only [test,Dispatch.Frame.transitiveTest,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h x => h x (L.full x),fun h x _ => h x⟩

end Labels

namespace Input

variable {α : Type} {Γ : Context α} {L : α → Labels}
variable (h : Input Γ L)
include h

theorem reps : PermList Γ (fun a => (L a).reps.map (L a).augmented.act) := by
  let v := fun a => (L a).augmented
  let s := fun a => (L a).F.N.gens
  let x := fun a => (L a).start
  let u := fun a => ⇑(L a).F.act
  let z := fun a => ⇑(v a).act
  let t := fun a => ⇑(L a).act
  have hz := join_list (m := fun a => (L a).k) s u z t h.data.degree h.size h.data.gens h.action
    (fun a => left_action (L a).F.view (L a).ρ (L a).e)
    (fun a => right_action (L a).F.view (L a).ρ (L a).e)
  have hn := h.data.degree.add h.size
  have hx := h.data.degree.congr (fun a => (L a).start_val.symm)
  refine Atom.Probe.orbitOf v s (X := fun a => Label (L a).B) (fun a => (L a).ρ)
    (fun a => (L a).first) (fun a g => ((v a).e ((v a).D.ρ.act (x a) g)).val)
    ?_ hn (h.size.congr fun a => (L a).size.symm) hz (Atom.Probe.label v x hn hx)
  intro a g k
  change ((L a).augmented.e ((L a).augmented.D.ρ.act (L a).start g)).val =
    ((L a).augmented.e ((L a).augmented.D.ρ.act (L a).start k)).val ↔ _
  rw [Labels.probe_val,Labels.probe_val,Nat.add_right_inj,Fin.val_inj,Equiv.apply_eq_iff_eq]

theorem count : Num Γ (fun a => (L a).reps.length) :=
  Atom.Probe.length (fun a => (L a).augmented) (fun a => (L a).reps) h.reps

theorem orbit : Word Γ (fun a => Codec.nat.list.put
    ((L a).orbit.map fun x => ((L a).e x).val)) := by
  let v := fun a => (L a).augmented
  let s := fun a => (L a).reps
  let n := fun a => (s a).length
  let u := fun z : Σ a, Fin (n a) => v z.1
  have hn := h.data.degree.add h.size
  have hx := h.data.degree.congr (fun a => (L a).start_val.symm)
  have hg := Atom.Probe.read v s hn h.reps
  have hv := Atom.Probe.move u (fun z => (L z.1).start) (fun z => (s z.1).get z.2)
    (hn.liftFin n) (hx.liftFin n) hg
  have hi : Num (Γ.bindFin n) (fun z => ((L z.1).e ((L z.1).ρ.act (L z.1).first
      ((s z.1).get z.2))).val) := (hv.sub (h.data.degree.liftFin n)).congr (fun z => by
    change ((L z.1).augmented.e ((L z.1).augmented.D.ρ.act (L z.1).start
      ((s z.1).get z.2))).val - (L z.1).F.n = _
    rw [Labels.probe_val,Nat.add_sub_cancel_left])
  have hw := Restrict.map_fields_word (l := s)
    (f := fun a g => ((L a).e ((L a).ρ.act (L a).first g)).val) h.count hi
  apply (h.count.put.append hw).congr
  intro a
  change _ = Codec.nat.put ((L a).orbit.map fun x => ((L a).e x).val).length ++
      fields ((L a).orbit.map fun x => ((L a).e x).val)
  rw [Labels.orbit,Dispatch.Frame.orbitList,List.map_map,List.length_map]
  rfl

end Input

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks
