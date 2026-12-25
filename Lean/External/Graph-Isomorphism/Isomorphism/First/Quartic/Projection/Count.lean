module

public import Isomorphism.First.Quartic.Projection.Compute
public import Isomorphism.First.Quartic.Projection.Power
public import Isomorphism.First.Quartic.Projection.Prepare
public import GIMachine.First.Affine.Chart.Locate.Branch.Arithmetic

@[expose] public section

/-!
# Obtaining the exact enumeration limit from the packet

The middle machine step expands a power of two in front of the
original input. The second formula uses capped multiplication at
every step, even when the block count is zero and the local factorial
is much larger than the actual wreath bound.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First ShortRead.Second
open First.Affine.Chart.Locate.Branch (cap_product factorial)

variable {α : Type} {Γ : Context α} {c m q : α → ℕ}

theorem capped_power (hc : Num Γ c) (hm : Num Γ (fun a => min (c a) (m a))) (hq : Num Γ q) :
    Num Γ (fun a => min (c a) (m a ^ q a)) := by
  let v := fun a i => ones (min (c a) (m a ^ i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  refine Word.iterate (v := v) ?_ hq ?_ hc ?_
  · exact (Cap.minimum hc (Num.const _ 1)).ones
  · have u : Num Δ (fun z => c z.1) := hc.pull Prod.fst some (fun _ _ => rfl)
    have b : Num Δ (fun z => min (c z.1) (m z.1)) := hm.pull Prod.fst some (fun _ _ => rfl)
    have x : Num Δ (fun z => min (c z.1) (m z.1 ^ z.2)) := Word.input Δ none
    apply (Cap.minimum u (x.mul b)).ones.congr
    intro z
    simp only [v, cap_product, Nat.pow_succ]
  · intro a i _
    simp only [v, ones_length]
    exact min_le_left _ _

def input (x : Job) := project x.N x.t

def initial (x : Job) := Codec.nat.put (exponent x.t) ++ input x

def expanded (x : Job) := Codec.nat.put (2 ^ exponent x.t) ++ input x

theorem before : Word (Restrict.single input) initial := by
  have h := Restrict.input input
  have p := (parse_project (d := Job.d) (t := Job.t) (N := Job.N) h).2
  have u := p.degree.mul (Cap.log_num (p.degree.add (Num.const _ 2)))
  have v := p.blocks.mul (Cap.log_num (p.blocks.add (Num.const _ 2)))
  exact ((u.mul p.blocks).add v).put.append h

theorem bound_num {d : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    (p : ShortRead.Packet Γ (fun a => (t a).packet))
    (cap : Num Γ (fun a => 2 ^ exponent (t a))) :
    Num Γ (fun a => (t a).cardinalBound) := by
  have left := capped_power (m := fun a => (t a).J.degree.factorial) cap
    (factorial cap p.degree) p.blocks
  have right := factorial cap p.blocks
  apply (Cap.minimum cap (left.mul right)).congr
  intro a
  exact (cap_product (2 ^ exponent (t a)) ((t a).J.degree.factorial ^ (t a).q)
    (t a).q.factorial).trans (min_eq_right (lower (t a)))

theorem compute : Word (Restrict.single expanded) (fun x => answer x.t x.t.exhaustive) := by
  have h := Restrict.input expanded
  have cap : Num (Restrict.single expanded) (fun x => 2 ^ exponent x.t) :=
    h.headField.congr fun _ => field_zero _ _
  have raw : Word (Restrict.single expanded) input :=
    (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  have p := (parse_project (d := Job.d) (t := Job.t) (N := Job.N) raw).2
  exact exhaustive_word (d := Job.d) (N := Job.N) (t := Job.t) raw
    (bound_num (d := Job.d) (t := Job.t) p cap)

end GI.RAM.QuarticProjection
