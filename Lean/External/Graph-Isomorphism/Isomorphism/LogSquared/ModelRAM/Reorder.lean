module

public import Isomorphism.LogSquared.ModelRAM.Functions

@[expose] public section

/-! # Filtering injective endomaps and reading the corresponding permutations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ} {f : ∀ i, Fin (m i) → Fin (m i)}

theorem distinct_test (hm : Num Γ m) (h : Word Γ (fun i => mapCode (f i))) :
    Num Γ (fun i => bit (distinct (f i) = true)) := by
  let n := fun z : Σ i, Fin (m i) => m z.1
  have j := Num.finIndex Γ m
  have k := Num.finIndex (Γ.bindFin m) n
  have x := map_value (Γ := Γ.bindFin m) (f := fun z => f z.1) (h.liftFin m) Sigma.snd j
  have y := map_value (Γ := (Γ.bindFin m).bindFin n) (f := fun z => f z.1.1) ((h.liftFin m).liftFin n) Sigma.snd k
  have b := bit_not (bit_and (bit_eq_num (x.liftFin n) y)
    (bit_not (bit_eq_num (j.liftFin n) k)))
  apply (bit_forall hm (q := fun i j => ∀ k, f i j = f i k → j = k)
    (bit_forall (hm.liftFin m) (q := fun z k => f z.1 z.2 = f z.1 k → z.2 = k)
      (b.congr fun z => by simp only [Fin.ext_iff,not_and,not_not]))).congr
  intro i
  simp only [distinct,decide_eq_true_eq]

theorem Space.bijections (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Archive.Visible Γ (fun _ => mapCode) (fun i => ModelPlay.bijections (m i)) := by
  have w := s.endomaps pos
  apply w.filter (fun _ => distinct)
  exact distinct_test (Γ := Γ.bindFin fun i => (functions (m i)).length) (s.dim.liftFin (fun i => (functions (m i)).length))
    (f := fun z => (functions (m z.1)).get z.2) w.entries

theorem numbered (h : Word Γ (fun i => mapCode (f i))) (hm : Num Γ m)
    (p : ∀ i, Equiv.Perm (Fin (m i))) (e : ∀ i, ⇑(p i) = f i) :
    Scan.Table Γ p := by
  apply Scan.table hm
  apply (map_value (Γ := Γ.bindFin m) (f := fun z => f z.1) (h.liftFin m) Sigma.snd (Num.finIndex Γ m)).congr
  intro z
  rw [← e]

end GI.LogSquared.Wide.Wire.ModelPlay
end
