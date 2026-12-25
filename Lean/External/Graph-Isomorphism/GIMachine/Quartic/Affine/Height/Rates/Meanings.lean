module

public import GIMachine.Quartic.Affine.Height.Rates.Price

@[expose] public section

/-!
# Reading the three branch outputs as intrinsic group data

The small-degree branch uses the exact order logarithm. A recognized
large alternating degree determines all three outputs. In particular
the late flag tests both the alternating case and failure of type I.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Height GI.Height.Compute GI.Service GI.RAM.Quartic

private theorem meanings (v : Atom.View) [IsSimpleGroup v.G] [Group.IsPerfect v.G]
    (s : List v.G) (hs : listGroup s = ⊤) :
    let n := Nat.log 2 (v.D.order s)
    let d := (Detect.recognize v.D s hs).getD 0
    (if d = 0 then multiplier * cap n else Alternating.price d) = price v.G ∧
    (if d = 0 then bit (n < cutoff) else bit (Alternating.TypeI d)) = bit (TypeI v.G) ∧
    (if d = 0 then 0 else bit (¬Alternating.TypeI d)) = bit (late v.G = true) := by
  dsimp only
  cases h : Detect.recognize v.D s hs with
  | none =>
    have small := (Detect.recognize_none v.D s hs).mp h
    obtain ⟨hp,ht⟩ := short_price small
    have early : ¬late v.G = true := fun h => small.not_ge (late_large h)
    rw [GI.Tables.Fixed.Recognition.order_eq v.D s hs,hp,ht,bit_false early]
    exact ⟨rfl,rfl,rfl⟩
  | some j =>
    obtain ⟨hj,⟨e⟩⟩ := (Detect.recognize_iff v.D s hs).mp h
    have h5 : 5 ≤ j := by omega
    simp [show j ≠ 0 by omega,price_alt h5 e,typeI_alt h5 e,late_iff,letters_eq h5 e,h5]

theorem fees {α : Type} {Γ : Context α}
    (v : α → Atom.View) [∀ a, IsSimpleGroup (v a).G] [∀ a, Group.IsPerfect (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (ho : Word Γ (fun a => Binary.code ((v a).D.order (s a))))
    (hd : Num Γ (fun a => (Detect.recognize (v a).D (s a) (hs a)).getD 0)) :
    Num Γ (fun a => price (v a).G) ∧ Num Γ (fun a => bit (TypeI (v a).G)) ∧
      Num Γ (fun a => bit (late (v a).G = true)) := by
  have bits := Binary.log ho
  have ordinary := (Num.const Γ multiplier).mul (Price.capped bits)
  have early := Price.cutoff_test bits
  obtain ⟨alt,inner⟩ := Price.alternating hd
  have h := fun a => meanings (v a) (s a) (hs a)
  have z := Num.const Γ 0
  exact ⟨(hd.iteEq z ordinary alt).congr (fun a => (h a).1),
    (hd.iteEq z early inner).congr (fun a => (h a).2.1),
    (hd.iteEq z z (bit_not inner)).congr (fun a => (h a).2.2)⟩

end GI.RAM.First.Quartic.Inflation.Affine.Height
