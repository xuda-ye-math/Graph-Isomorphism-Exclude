module

public import Isomorphism.Quartic.Affine.Digit.Read
public import Isomorphism.Quartic.Affine.Digit.Witness
public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.Quartic.Solvable.Selection.Pick
public import GIMachine.First.Affine.Chart.Letters.Last

@[expose] public section

/-!
# Computing the two ordered choices of the inspection

Generator tests use only the parent action. Detecting the moving
row requires two evaluations of the induced projection at the same
destination index.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {i : ℕ}

theorem row_equal {p : α → ℕ} [∀ a, Fact (p a).Prime] {V : α → Type}
    [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (c : ∀ a, Coordinates (ZMod (p a)) (V a)) (x y : ∀ a, V a)
    (hx : Word Γ (fun a => Elimination.row (c a).tests (x a)))
    (hy : Word Γ (fun a => Elimination.row (c a).tests (y a))) :
    Num Γ (fun a => bit (x a = y a)) := by
  apply (Principal.equal_num hx hy).congr
  intro a
  have h : Function.Injective (Elimination.row (c a).tests) :=
    Codec.nat.list.injective.comp (values_injective (c a))
  exact congrArg bit (propext h.eq_iff)

namespace Visible

section

variable {z : α → Case i} (h : Visible Γ z)
include h

theorem tests : Num (Γ.bindFin fun a => (z a).T.gens.length)
    (fun y => bit ((z y.1).M.action.act ((z y.1).T.gens.get y.2) (z y.1).v = (z y.1).v)) := by
  let n := fun a => (z a).T.gens.length
  have ha := (h.liftFin n).act (fun y => (z y.1).T.gens.get y.2) h.entries
    (fun y => (z y.1).v) (h.source.liftFin n)
  exact row_equal (Γ := Γ.bindFin n) (p := fun y => (z y.1).p)
    (V := fun y => (z y.1).M.V) (fun y => (z y.1).M.coords) _ _ ha (h.source.liftFin n)

theorem moving : Num Γ (fun a => bit ((z a).moving = true)) := by
  have hg := First.Affine.Chart.Letters.every (l := fun a => (z a).T.gens)
    (p := fun a g => (z a).M.action.act g (z a).v = (z a).v) h.count h.tests
  exact (bit_not hg).congr fun a => congrArg bit (propext (z a).moving_eq.symm)

theorem defect (g : ∀ a, (z a).M.G) (hg : Scan.Table Γ (fun a => (z a).u (g a)))
    (j : ∀ a, (z a).r.Row) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit ((z a).defect (g a) (j a) = true)) := by
  let k := fun a => (z a).r.outer.act (j a) (g a)
  have hk := h.outer j hj g hg
  have ha := h.act g hg (fun a => (z a).v) h.source
  have hl := h.row k hk (fun a => (z a).M.action.act (g a) (z a).v) ha
  have hr := h.row k hk (fun a => (z a).v) h.source
  have he := row_equal (p := fun a => (z a).p) (V := fun a => (z a).r.child.V)
    (fun a => (z a).r.child.coords) _ _ hl hr
  exact (bit_not he).congr fun a => congrArg bit (propext ((z a).defect_iff _ _).symm)

end

variable {z : α → Witness i} (h : Visible Γ (fun a => (z a).toCase))
include h

theorem selected_generator : Scan.Table Γ (fun a => (z a).u (z a).w.g.val) := by
  let n := fun a => (z a).T.gens.length
  have tests : Num (Γ.bindFin n) (fun y =>
      bit ((z y.1).toCase.bad ((z y.1).T.gens.get y.2) = true)) :=
    (bit_not h.tests).congr fun y => congrArg bit (propext ((z y.1).toCase.bad_iff _).symm)
  have pick := Solvable.Selection.pick (fun a => (z a).T.gens) (fun a => (z a).toCase.bad)
    (fun a g => (Codec.permutation (z a).m).put ((z a).u g)) h.count tests h.entries
    (Scan.Table.identity h.parent.degree)
  apply Word.congr pick
  intro a
  rw [(z a).selectors.1]
  rfl

theorem selected_row : Num Γ (fun a => (z a).w.i.val) := by
  let xs := fun a => List.finRange (z a).r.reps.length
  let k := fun a => (xs a).length
  have hk : Num Γ k := h.rows.congr fun _ => List.length_finRange.symm
  have hj : Num (Γ.bindFin k) (fun y => ((xs y.1).get y.2).val) :=
    (Num.finIndex Γ k).congr fun y => by simp [xs]
  have tests := (h.liftFin k).defect (fun y => (z y.1).w.g.val)
    ((selected_generator h).liftFin k) (fun y => (xs y.1).get y.2) hj
  have pick := Solvable.Selection.pick xs (fun a => (z a).toCase.defect (z a).w.g.val)
    (fun _ j => Codec.nat.put j.val) hk tests hj.put (Word.const Γ [])
  apply pick.headField.congr
  intro a
  simp only [xs,(z a).selectors.2,Option.map_some,Option.getD_some]
  simpa only [List.append_nil] using field_zero (z a).w.i.val []

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Digit
