module

public import Isomorphism.First.Quartic.Projection.Cyclic.Model
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# The loop over power quotients

The independent product can initially have more generators than the
square of the faithful degree. After the first step the square bound
holds even if the previous comparison failed. The loop therefore
reserves the initial wire length plus one compressed answer.
-/

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful Formula ShortRead.Second

def capacity {d : ℕ} (t : TopQuestion d) :=
  let m := t.points+t.points
  (pairs t (t.checkLevels 0)).length + (Payload.listBound m + Payload.permBound m + 1)

theorem capacity_bound {d : ℕ} (t : TopQuestion d) (j : ℕ) :
    (pairs t (t.checkLevels j)).length ≤ capacity t := by
  cases j with
  | zero => exact Nat.le_add_right _ _
  | succ j =>
    apply le_trans _ (Nat.le_add_left _ _)
    let m := t.points + t.points
    unfold pairs ShortRead.Pullback.reply
    rw [TopQuestion.checkLevels]
    cases h : (t.compareLevel (j+1) (t.checkLevels j)).answer with
    | none => exact Nat.le_add_left 1 _
    | some z =>
      let v := z.project (Wreath.square t.faithful)
      change (true :: (Payload.cosetCodec m).put v).length ≤ _
      rw [List.length_cons]
      apply Nat.add_le_add_right (Payload.coset_length v _) 1
      rw [show v.generators = z.generators.map (Wreath.square t.faithful) from rfl,
        List.length_map]
      exact t.compare_length _ _ h

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem capacity_num (h : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Num Γ (fun a => capacity (t a)) := by
  have n := points_num (t := t) h
  have m := n.add n
  have one := Num.const Γ 1
  have perm := (m.add one).add (m.mul (m.add one))
  have sq := (m.mul m).congr (n := fun a => ((t a).points + (t a).points)^2)
    (fun _ => (pow_two _).symm)
  have l := (sq.add one).add (sq.mul perm)
  exact (initial (t := t) h).length.add ((l.add perm).add one)

def iterations {d : ℕ} (t : TopQuestion d) := t.J.degree + 1

theorem iterate (hc : Word Γ (fun a => capped (N a) (t a)))
    (hf : ∀ a, FitsPowers (N a) (t a))
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α) (j : β → ℕ),
      Word Δ (fun b => capped (N (e b)) (t (e b))) →
      (∀ b, FitsPowers (N (e b)) (t (e b))) →
      Num Δ j → (∀ b, j b < iterations (t (e b))) →
      Word Δ (fun b => pairs (t (e b)) ((t (e b)).checkLevels (j b))) →
      Word Δ (fun b => pairs (t (e b)) ((t (e b)).checkLevels (j b+1)))) :
    Word Γ (fun a => answer (t a) (t a).byPowers) := by
  have p := (parse_project (N := N) (t := t) (parse_capped (N := N) (t := t) hc).2).2
  let k := fun a => iterations (t a)
  let v := fun a i => pairs (t a) ((t a).checkLevels i)
  let Δ := (Γ.bindFin k).adjoin (fun z => v z.1 z.2.val)
  have init := initial (t := t) p
  have count : Num Γ k := p.degree.add (Num.const Γ 1)
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) :=
    step (Δ := Δ) Sigma.fst (fun z => z.2.val)
      (hc.pull Sigma.fst (fun i => some (some i)) (fun _ _ => rfl))
      (fun z => hf z.1) ((Num.finIndex Γ k).pull id some (fun _ _ => rfl))
      (fun z => z.2.isLt) (Word.input Δ none)
  have all := Word.iterateFin (v := v) init count next (capacity_num (t := t) p)
    (fun a i _ => capacity_bound (t a) i)
  exact finish (t := t) (fun a => (t a).tested) (points_num (t := t) p) all

end GI.RAM.QuarticProjection.Cyclic
