module

public import Isomorphism.LogSquared.TupleRAM.Edges
public import Isomorphism.LogSquared.ClassRAM.Indices

@[expose] public section

/-! # Discarding exactly the repetitions in the projected chain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay ModelPlay Star.Residual CosetPlay
variable {a : α → Deck} {φ : ∀ i, (q i).d.G →* (a i).G}

variable (w : Mapped Γ q a φ) {j : ∀ i, Fin ((q i).chosen.length+1)}

theorem strict_iff (b : Deck) (v : Link b.G) :
    strict (destination b) v = true ↔ ¬ ∀ g : b.G, ¬ (g ∈ v.high.group ∧ ¬ g ∈ v.low.group) := by
  let := (destination b).finite
  rw [strict,decide_eq_true_eq]
  constructor
  · intro hn h
    have he : v.low.group = v.high.group := le_antisymm v.le
      fun g hg => Classical.byContradiction fun hl => h g ⟨hg,hl⟩
    exact hn (congrArg (fun U : Star.Node b.G => (U.points (destination b)).length) (Star.Node.equal he))
  intro h he
  have eq := v.le.eq_or_lt.resolve_right fun ht => (v.low.decreases (destination b) v.high ht).ne he.symm
  exact h fun _ hg => hg.2 (eq.ge hg.1)

include w

theorem drop_test (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (strict (destination (a i)) (edge (q i) (a i) (φ i) (j i)) = true)) := by
  let n := MatchPlay.size a
  let t := w.lift n
  have l := low t (j := fun z => j z.1) (hj.liftFin n) w.target.row
  have r := high t (j := fun z => j z.1) (hj.liftFin n) w.target.row
  have b := w.target.all (P := fun i x => ¬ (x ∈ (edge (q i) (a i) (φ i) (j i)).high.group ∧
    ¬ x ∈ (edge (q i) (a i) (φ i) (j i)).low.group)) (bit_not (bit_and r (bit_not l)))
  exact (bit_not b).congr fun _ => congrArg bit (propext (strict_iff _ _)).symm

theorem indices :
    Archive.Visible Γ (fun _ => ClassPlay.number) (fun i => positions (q i) (a i) (φ i)) := by
  let k := fun i => (q i).chosen.length + 1
  exact ClassPlay.keep_positions (w.tests.chosen.count.add (Num.const Γ 1))
    (fun i => strict (destination (a i)) ∘ edge (q i) (a i) (φ i))
    (drop_test (w.lift k) (j := Sigma.snd) (Num.finIndex Γ k))

end GI.LogSquared.Wide.Wire.TuplePlay
end
