module

public import Isomorphism.First.Quartic.Projection.Cap
public import Isomorphism.First.Quartic.Projection.After

@[expose] public section

/-!
# A common projection program after the elementary tests

All three components restore the same register file. The cap construction
and the bounded comparison run once, including when the final procedure
is called. Their polynomial charges are independent of the coset replies.
-/

noncomputable section

namespace GI.RAM.QuarticProjection

open GI.Faithful GI.Faithful.Ordinary First ShortRead.Second

def calculator (k : ℕ) := Classical.choose (pay_cap k)
def calcCost (k : ℕ) := Classical.choose (Classical.choose_spec (pay_cap k))
def calcPower (k : ℕ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (pay_cap k)))

def reader (L : Listing) := Level.compile (compare_input L)

def layerCode (k : ℕ) (L : Listing) (q : Program) : Program :=
  .seq (calculator k) (.seq ((reader L).code (k+3)) (forward q))

def layerCost (k : ℕ) (L : Listing) (A : ℕ) :=
  5 + calcCost k + (reader L).A * 4^(reader L).b + A

def layerPower (k : ℕ) (L : Listing) (b : ℕ) :=
  max (calcPower k) (max (reader L).b b)

theorem capped_length {d N : ℕ} (t : TopQuestion d) (h : t.measure ≤ N) :
    (capped N t).length+1 ≤ 4*(projectedCap d N+2+d) := by
  have hN : N ≤ projectedCap d N := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have := project_size t h
  rw [capped, List.length_append, Codec.nat_length]
  omega

theorem layer_run (k : ℕ) (L : Listing) (e : ℕ) {i d N : ℕ} {t : TopQuestion d}
    (h : NeedsLayers i N t) (next : BeyondLayers i N t → t.Reply × ℕ)
    (s : State) (hd : s.reg 26 = Codec.nat.put d) (hs : Clean k s) (q : Program) (A b : ℕ)
    (run : ∀ v, let z := next v
      RunsTo q (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
        (A * (projectedCap d N + 2 + d + z.2)^b)) :
    let z := comparison e h next
    RunsTo (layerCode k L q) (s.set 0 (project N t)) (s.set 0 (answer t z.1))
      (layerCost k L A * (N+2+d+z.2)^(layerPower k L b)) := by
  let z := comparison e h next
  let n := N+2+d+z.2
  let u := layerPower k L b
  have hn : 0 < n := by unfold n; omega
  have hcap : projectedCap d N ≤ z.2 := comparison_lower e h next
  have v : projectedCap d N + 2 + d ≤ n := by unfold n; omega
  have pre := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (pay_cap k)))
  have a : RunsTo (calculator k) (s.set 0 (project N t)) (s.set 0 (capped N t))
      (calcCost k * n ^ u) :=
    (pre d N t s h.1.1 hd hs).mono (Cap.scale v hn (le_max_left _ _))
  have hh : high (k+3) (s.set 0 (capped N t)) := fun i hi =>
    (s.set_other (by omega : i ≠ 0) _).trans (hs i (.inr (by omega)))
  have r := (reader L).run (k+3) (⟨⟨d,N,t⟩,h.1.1⟩ : Task) _ hh (State.set_here ..)
  rw [State.set_set] at r
  have z₁ := r.mono (Cap.scale (show (capped N t).length+1 ≤ 4*n from
    (capped_length t h.1.1).trans (Nat.mul_le_mul_left _ v))
    (Nat.mul_pos (by decide) hn) (le_refl _))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at z₁
  have z₂ := z₁.mono (Cap.scale (le_refl n) hn
    (show (reader L).b ≤ u by unfold u layerPower; omega))
  have z₃ := (forward_run e h next s q A b run).mono
    (Nat.add_le_add_left (Cap.scale (le_refl n) hn
      (show b ≤ u by unfold u layerPower; omega)) 3)
  refine (a.seq (z₂.seq z₃)).mono ?_
  change _ ≤ layerCost k L A * n^u
  rw [layerCost, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hv := Nat.one_le_pow u n hn
  omega

variable {k : ℕ} {c : Rules} {U : ∀ d, 5 ≤ d → Unlisted d c.index}

def layers (L : Listing) (e : ℕ) (P : UnlistedProgram k U) :
    Layers k (c := c) (fun d hd => (U d hd).extend e) where
  code := layerCode k L P.code
  A := layerCost k L P.A
  b := layerPower k L P.b
  run d hd N t h s hp hs :=
    layer_run k L e h ((U d hd).run N t) s hp hs P.code P.A P.b
      (fun v => P.run d hd N t v s hp hs)

end GI.RAM.QuarticProjection
