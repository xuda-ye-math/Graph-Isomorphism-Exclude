module

public import GIMachine.Quartic.Solvable.Scale.Root
public import GIMachine.Quartic.Solvable.Family.Packet

@[expose] public section

/-!
# Bit lengths of individual requests and replies

All bounds use the original prime and the common path capacity.
Restriction and quotienting leave the numbered degree unchanged.
A compressed reply fits the same generator reserve as a subgroup
input, while a family may have a quadratic number of blocks.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scale

open GI.FiniteAlgebra.Dispatch GI.Tables

variable {F : Frame} {c : Cost.Capacity F.P} {h k : ℕ} (fit : Cost.Fits c F.N h)

include fit

theorem degree : F.n+1 ≤ base F.p c.b c.g :=
  (Nat.succ_le_succ ((points F).symm.le.trans fit.points)).trans (succ_b _ _ _)

theorem width : F.N.width+1 ≤ base F.p c.b c.g :=
  (Nat.succ_le_succ fit.width).trans (succ_b _ _ _)

theorem dimension : F.N.dimension+1 ≤ base F.p c.b c.g :=
  (Nat.succ_le_succ F.N.dimension_width).trans (width fit)

theorem group (s : List F.N.G) (hs : s.length ≤ c.g) :
    (F.groupWord s).length ≤ (base F.p c.b c.g)^5 := by
  have h₂ := two F.p c.b c.g
  have hm := Size.list (Codec.permutation F.n) (s.map F.act) h₂
    (Size.one (by rw [List.length_map]; exact hs.trans (le_g _ _ _))) (by decide : 1 ≤ 2)
    (fun g _ => Size.permutation (degree fit) g)
  exact Size.up h₂ hm (by decide)

theorem reply_size (z : Option (GeneratorCoset F.N.G))
    (short : ∀ b, z = some b → b.generators.length ≤ Nat.card F.P * Nat.card F.P) :
    (reply F.act z).length ≤ (base F.p c.b c.g)^8 := by
  have h₂ := two F.p c.b c.g
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  cases z with
  | none => exact Size.up h₂ h₁ (by decide)
  | some b =>
    have hg := group fit b.generators ((short b rfl).trans fit.degree)
    have hr := Size.permutation (degree fit) (F.act b.rep)
    change (true :: (F.groupWord b.generators ++
      (Codec.permutation F.n).put (F.act b.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ hg hr) h₁) (by decide)

theorem rows (xs : List F.N.V) (hx : xs.length ≤ F.N.width) :
    (F.rows xs).length ≤ (base F.p c.b c.g)^5 :=
  Affine.rows_bound F.N.coords (two _ _ _) (le_p _ _ _)
    ((le_max_right _ _).trans (fit.width.trans (le_b _ _ _))) xs
    (hx.trans (fit.width.trans (le_b _ _ _)))

theorem family (B : F.N.Family k) (hB : Cost.FamilySize c B) :
    (Family.packet F B).length ≤ (base F.p c.b c.g)^10 :=
  Family.size F B (two _ _ _) (le_p _ _ _) (fit.width.trans (le_b _ _ _))
    (hB.size.trans (Nat.pow_le_pow_left (le_b _ _ _) _))
    (fun i => (hB.lengths i).trans (fit.width.trans (le_b _ _ _)))

omit fit in
theorem packet {X : Job} {c : Cost.Capacity X.P} (fit : Cost.Fits c X.N h) :
    X.packet.length ≤ (base X.p c.b c.g)^16 :=
  X.size (two _ _ _) (succ_p _ _ _) (degree (F := X.toFrame) fit)
    (width (F := X.toFrame) fit) (fit.count.trans (le_g _ _ _))

end GI.RAM.First.Quartic.Inflation.Solvable.Scale
