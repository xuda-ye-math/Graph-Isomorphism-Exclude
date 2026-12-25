module

public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# Ordered Schreier generators and point stabilizers

Representatives are selected by the first equal image. Both the fixed
point case and a failed search return the identity, as in the abstract
sift. The final compression keeps exactly the prescribed sublist.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X) (g : ∀ a, (v a).G)

theorem defaultOne (u : ∀ a, Option (v a).G) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (u a).toList.map (v a).act)) :
    Scan.Table Γ (fun a => (v a).act ((u a).getD 1)) := by
  apply (Word.iteEq hs.count (Num.const Γ 0) (Scan.Table.identity hn) hs.data).congr
  intro a
  dsimp only
  cases u a with
  | none => simp only [Option.getD_none, map_one]; rfl
  | some h =>
    change (if 1 = 0 then _ else ((Codec.permutation (v a).n).put ((v a).act h) ++ [])) = _
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), List.append_nil]
    rfl

theorem hit (y : ∀ a, (v a).X) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hy : Num Γ (fun a => ((v a).e (y a)).val)) :
    PermList Γ (fun a => ((s a).find? (fun r =>
      decide ((v a).D.ρ.act (x a) r = y a))).toList.map (v a).act) := by
  apply find v s _ hn hs
  let t := fun a => (s a).length
  have img := move (fun z : Σ a, Fin (t a) => v z.1) (fun z => x z.1)
    (fun z => (s z.1).get z.2) (hn.liftFin t) (hx.liftFin t) (read v s hn hs)
  apply (img.iteEq (hy.liftFin t) (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, decide_eq_true_eq]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem representative (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Scan.Table Γ (fun a => (v a).act (Sift.representative (v a).D.ρ (x a) (s a) (g a))) := by
  let y := fun a => (v a).D.ρ.act (x a) (g a)
  have hy := move v x g hn hx hg
  have h := hit v s x y hn hs hx hy
  have table := defaultOne v (fun a => (s a).find? (fun r =>
    decide ((v a).D.ρ.act (x a) r = y a))) hn h
  apply (Word.iteEq hy hx (Scan.Table.identity hn) table).congr
  intro a
  simp only [Sift.representative, y, Fin.val_inj, Equiv.apply_eq_iff_eq]
  split
  · rw [map_one]
  · rfl

theorem residual (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Scan.Table Γ (fun a => (v a).act (Sift.residual (v a).D.ρ (x a) (s a) (g a))) := by
  apply Word.congr (hg.mul ((representative v s x g hn hs hx hg).inv hn) hn)
  intro a
  simp only [Sift.residual, map_mul, map_inv]

theorem product (b : ∀ a, (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hg : Scan.Table Γ (fun a => (v a).act (g a)))
    (hb : Scan.Table Γ (fun a => (v a).act (b a))) :
    Scan.Table Γ (fun a => (v a).act (g a * b a)) := by
  apply Word.congr (hg.mul hb hn)
  intro a
  simp only [map_mul]

theorem stabRow (t : ∀ a, List (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hg : Scan.Table Γ (fun a => (v a).act (g a)))
    (ht : PermList Γ (fun a => (t a).map (v a).act)) :
    PermList Γ (fun a => (t a).map (fun u =>
      (v a).act (Sift.residual (v a).D.ρ (x a) (s a) (g a * u)))) := by
  let m := fun a => (t a).length
  let u := fun z : Σ a, Fin (m a) => v z.1
  let b := fun z : Σ a, Fin (m a) => (t z.1).get z.2
  have h := product u (fun z => g z.1) b (hn.liftFin m) (hg.liftFin m) (read v t hn ht)
  have r := residual u (fun z => s z.1) (fun z => x z.1)
    (fun z => g z.1 * b z) (hn.liftFin m) (hs.liftFin m) (hx.liftFin m) h
  exact mapTables (l := t) (fun a u =>
    (v a).act (Sift.residual (v a).D.ρ (x a) (s a) (g a * u))) (length v t ht) r

theorem stabilizer (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    PermList Γ (fun a => (Sift.stabilizerList (v a).D.ρ (x a) (s a)).map (v a).act) := by
  let r := fun a => Sift.orbitReps (v a).D.ρ (x a) (s a)
  let m := fun a => (r a).length
  have hr := orbit v s x hn hs hx
  have letters : PermList Γ (fun a => (Sift.letters (s a)).map (v a).act) := by
    apply Word.congr (hs.letters hn)
    intro a
    simp only [Sift.letters, List.map_append, List.map_map, Function.comp_def, map_inv]
  have row := stabRow (fun z : Σ a, Fin (m a) => v z.1) (fun z => r z.1) (fun z => x z.1)
    (fun z => (r z.1).get z.2) (fun z => Sift.letters (s z.1)) (hn.liftFin m)
    (hr.liftFin m) (hx.liftFin m) (read v r hn hr) (letters.liftFin m)
  apply Word.congr (collect (l := r) (fun a g => (Sift.letters (s a)).map (fun u =>
    (v a).act (Sift.residual (v a).D.ρ (x a) (r a) (g * u)))) (length v r hr) row)
  intro a
  simp only [Sift.stabilizerList, Sift.schreierList, List.map_flatMap,
    List.map_map, Function.comp_def, r]

theorem fix (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    PermList Γ (fun a => ((v a).D.fix (x a) (s a)).map (v a).act) :=
  short v (fun a => Sift.stabilizerList (v a).D.ρ (x a) (s a)) hn (stabilizer v s x hn hs hx)

end GI.RAM.First.Atom.Probe
