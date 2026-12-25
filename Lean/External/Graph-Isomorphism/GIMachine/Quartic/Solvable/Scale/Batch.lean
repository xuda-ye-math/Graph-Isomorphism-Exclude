module

public import GIMachine.Quartic.Solvable.Scale.Result
public import GIMachine.Quartic.Solvable.Branch.Gather

@[expose] public section

/-!
# Space for the ordered subgroup comparisons

A block decomposition has at most the square of the frame width
many parts. Thus both branch caps fit the twenty-ninth power of the
visible size. All partial lists, including the empty prefix, have
the same bounds as the complete batch.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scale

open GI.FiniteAlgebra.Dispatch GI.Tables

variable {F : Frame} {c : Cost.Capacity F.P} {h : ℕ} (fit : Cost.Fits c F.N h)

include fit

theorem commutingCap : F.N.dimension^29 ≤ (base F.p c.b c.g)^29 :=
  Nat.pow_le_pow_left ((Nat.le_succ _).trans (dimension fit)) _

theorem blockCap (m : ℕ) (hm : m ≤ F.N.pairs) : m^14 ≤ (base F.p c.b c.g)^29 := by
  have hh := (hm.trans fit.pairCount).trans (Nat.pow_le_pow_left (le_b F.p c.b c.g) _)
  have he := Nat.pow_le_pow_left hh 14
  rw [← Nat.pow_mul] at he
  exact Size.up (two _ _ _) he (by decide)

set_option maxHeartbeats 500000 in
theorem roster (ws : List F.N.G) (hw : ws.length ≤ (base F.p c.b c.g)^29) :
    (F.groupWord ws).length ≤ (base F.p c.b c.g)^32 := by
  have hl : (ws.map F.act).length ≤ (base F.p c.b c.g)^29 := by
    rw [List.length_map]; exact hw
  have hr := Size.list (Codec.permutation F.n) (ws.map F.act) (two F.p c.b c.g)
    hl (by decide : 1 ≤ 2) (fun g _ => Size.permutation (degree fit) g)
  exact hr

theorem child (s : List F.N.G) (z : Option (GeneratorCoset (listGroup s)))
    (short : ∀ b, z = some b → b.generators.length ≤ Nat.card F.P * Nat.card F.P) :
    (reply (F.restrict s).act z).length ≤ (base F.p c.b c.g)^8 := by
  let u := (F.restrict s).act
  have h₂ := two F.p c.b c.g
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  cases z with
  | none => exact Size.up h₂ h₁ (by decide)
  | some b =>
    have hs := (short b rfl).trans (fit.degree.trans (le_g F.p c.b c.g))
    have hg := Size.list (Codec.permutation F.n) (b.generators.map u) h₂
      (Size.one ((List.length_map _).le.trans hs)) (by decide : 1 ≤ 2)
      (fun g _ => Size.permutation (degree fit) g)
    have hr := Size.permutation (degree fit) (u b.rep)
    change (true :: ((Codec.permutation F.n).list.put (b.generators.map u) ++
      (Codec.permutation F.n).put (u b.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ hg hr) h₁) (by decide)

set_option maxHeartbeats 500000 in
theorem batch_of_mem (s ws : List F.N.G) (hw : ws.length ≤ (base F.p c.b c.g)^29)
    (z : F.N.G → Option (GeneratorCoset (listGroup s)))
    (short : ∀ w ∈ ws, ∀ b, z w = some b → b.generators.length ≤ Nat.card F.P * Nat.card F.P) :
    (Branch.batch F s ws z).length ≤ (base F.p c.b c.g)^39 := by
  let n := base F.p c.b c.g
  have h₂ := two F.p c.b c.g
  have hf : 2*n^8+1 ≤ n^10 := by
    rw [two_mul]
    have hr : n^8 + n^8 ≤ n^9 := Size.add (k := 8) h₂ le_rfl le_rfl
    exact Size.add (k := 9) h₂ hr (Nat.one_le_pow _ _ (by omega))
  have hb := LabelStack.frames_bound (fun w => reply (F.restrict s).act (z w)) ws (n^8)
    (fun w hm => child fit s (z w) (short w hm))
  exact hb.trans (Size.mul (k := 29) (m := 10) hw hf)

theorem batch (s ws : List F.N.G) (hw : ws.length ≤ (base F.p c.b c.g)^29)
    (z : F.N.G → Option (GeneratorCoset (listGroup s)))
    (short : ∀ w b, z w = some b → b.generators.length ≤ Nat.card F.P * Nat.card F.P) :
    (Branch.batch F s ws z).length ≤ (base F.p c.b c.g)^39 :=
  batch_of_mem fit s ws hw z (fun w _ => short w)

end GI.RAM.First.Quartic.Inflation.Solvable.Scale
