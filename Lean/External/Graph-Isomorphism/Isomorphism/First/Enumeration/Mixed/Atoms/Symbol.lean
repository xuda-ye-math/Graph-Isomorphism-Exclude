module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Signal

@[expose] public section

/-!
# Comparing stationary words before duplicate removal
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open Formula Image GI.RAM.First.Quartic.LabelScheme GI.Vector.Source.Atoms

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {n : α → ℕ} {B : ∀ i, Fin 4 → Finset (Fin (n i))}

open Equiv GI.Tables.Label.Letters

section

variable {m : ℕ} (B : Fin 4 → Finset (Fin m)) (J : Subgroup (Perm (Fin m)))

def admissible (g : Perm (Fin m)) := ∀ x, pattern B (g x) = pattern B x

def symbol (g : J) : Option (formal B J) :=
  if h : ∀ x, pattern B (g.val x) = pattern B x then
    some (toFormal B J ⟨g.val,g.property,h⟩)
  else none

theorem defined (g : J) : (symbol B J g).isSome = true ↔ admissible B g.val := by
  unfold symbol admissible
  split <;> simp_all

def agrees (g h : Perm (Fin m)) :=
  g.sign = h.sign ∧ ∀ x, x ∈ letters B → g x = h x

theorem reading (g h : stabilizer B J) :
    toFormal B J g = toFormal B J h ↔ agrees B g.val h.val := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,ker_iff,Subgroup.coe_mul,Subgroup.coe_inv,
    map_mul,map_inv,inv_mul_eq_one,agrees]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  rw [Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_eq,eq_comm]

theorem equality (g h : J) : symbol B J g = symbol B J h ↔
    (admissible B g.val ↔ admissible B h.val) ∧
    (admissible B g.val → agrees B g.val h.val) := by
  unfold symbol admissible
  split
  · rename_i hg
    split
    · rename_i hh
      simp only [Option.some.injEq,reading,hg,hh,iff_self,true_and,implies_true,true_implies]
    · rename_i hh
      simp [hg,hh]
  · rename_i hg
    split
    · rename_i hh
      simp [hg,hh]
    · rename_i hh
      simp [hg,hh]

end

namespace Table

variable (h : Table Γ B)
include h

theorem nonzero (a : ∀ i, Fin (n i)) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => bit (a i ∈ letters (B i))) :=
  (bit_not (h.color a ha (fun _ => false))).congr fun _ =>
    congrArg bit (propext (mem_letters _ _).symm)

theorem agreesAt {f g : ∀ i, Perm (Fin (n i))} (hf : Scan.Table Γ f) (hg : Scan.Table Γ g) :
    Num Γ (fun i => bit (agrees (B i) (f i) (g i))) := by
  have p := bit_eq_num (parity h.size hf) (parity h.size hg)
  have j := Num.finIndex Γ n
  have q := bit_eq_num ((hf.liftFin n).apply (j := Sigma.snd) j)
    ((hg.liftFin n).apply (j := Sigma.snd) j)
  refine bit_and (p.congr fun _ => by rw [Fin.val_inj,signCode.injective.eq_iff]) ?_
  exact bit_forall h.size (impliesBit ((h.liftFin n).nonzero Sigma.snd j)
    (q.congr fun _ => by rw [Fin.val_inj]))

variable {J : ∀ i, Subgroup (Perm (Fin (n i)))} (f g : ∀ i, J i)

theorem definedAt (hf : Scan.Table Γ (fun i => (f i).val)) :
    Num Γ (fun i => bit ((symbol (B i) (J i) (f i)).isSome = true)) :=
  (h.preserves hf).congr fun _ => congrArg bit (propext (defined _ _ _).symm)

theorem equalityAt (hf : Scan.Table Γ (fun i => (f i).val))
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Num Γ (fun i => bit (symbol (B i) (J i) (f i) = symbol (B i) (J i) (g i))) :=
  (bit_and (iffBit (h.preserves hf) (h.preserves hg))
    (impliesBit (h.preserves hf) (h.agreesAt hf hg))).congr
      fun _ => congrArg bit (propext (equality _ _ _ _).symm)

end Table

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

