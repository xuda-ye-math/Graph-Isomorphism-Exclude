module

public import GIMachine.First.Quartic.LabelScheme.Maps
public import GITheory.Table.Label.Tuple

@[expose] public section

/-!
# Comparing orbit elements from the layer tables

For a tuple, compare coordinates selected by the active roster. For a
cluster subset, compare membership of every inverse image. Neither test
requires a table indexed by the full orbit space.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme.Actions

open GI.Tables Formula Image
open GI.Faithful (Numbered Perm)

variable {α : Type} {Γ : Context α} {s d n : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    {R : ∀ i, Numbered (d i) (s i) (H i)} {ρ : ∀ i, RightAction (H i) (Fin (n i))}
open Affine.Chart

theorem move (h : Actions Γ R ρ) (g : ∀ i, H i)
    (hg : Scan.Table Γ (fun i => (R i).action (g i))) (x : ∀ i, Fin (n i))
    (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => ((ρ i).act (x i) (g i)).val) := by
  apply (((h.table g hg).inv h.degree).apply (j := x) hx).congr
  exact fun i => congrArg Fin.val ((ρ i).inv_toPerm_apply _ _)

theorem point (a : Actions Γ R ρ) (x : ∀ i, Fin (n i))
    (hx : Num Γ (fun i => (x i).val)) :
    Seed.Matches Γ ρ x (fun i => (R i).action) := by
  intro β Δ e port hp g h hg hh
  have b := a.pull e port hp
  have t := hx.pull e port hp
  apply (bit_eq_num (b.move g hg (fun z => x (e z)) t) (b.move h hh (fun z => x (e z)) t)).congr
  intro i
  simp only [Fin.val_inj]

variable {A : ∀ i, Finset (Fin (n i))}

theorem tuple (a : Actions Γ R ρ) (ha : SetWord Γ A) :
    Seed.Matches Γ (fun i => Label.tuple (ρ i) (A i)) (fun _ => Subtype.val)
      (fun i => (R i).action) := by
  intro β Δ e port hp g h hg hh
  let k := fun z => n (e z)
  have b := a.pull e port hp
  have x := Num.finIndex Δ k
  have active := ((ha.pull e port hp).liftFin k).mem Sigma.snd x
  have l := (b.liftFin k).move (fun z => g z.1) (hg.liftFin k) Sigma.snd x
  have r := (b.liftFin k).move (fun z => h z.1) (hh.liftFin k) Sigma.snd x
  have ok := bit_not (bit_and active (bit_not (bit_eq_num l r)))
  apply (bit_forall (q := fun i j => ¬(j ∈ A (e i) ∧
    ¬((ρ (e i)).act j (g i)).val = ((ρ (e i)).act j (h i)).val)) b.degree ok).congr
  intro i
  apply congrArg bit
  simp only [Fin.val_inj,not_and,not_not]
  exact propext ⟨fun p => funext fun j => p j j.property,
    fun p j hj => congrFun p ⟨j,hj⟩⟩

private theorem test {N : ℕ} {G : Type} [Group G] (τ : RightAction G (Fin N))
    (B : Finset (Fin N)) (g : G) (x : Fin N) :
    τ.toPerm g x ∈ B ↔ x ∈ (Subset.action τ).act B g := by
  rw [RightAction.toPerm_apply,Subset.mem_act]
  constructor
  · exact fun h => ⟨_,h,τ.inv_act x g⟩
  · rintro ⟨i,hi,rfl⟩
    rwa [τ.act_inv]

private theorem same (p q : Prop) : bit p = bit q ↔ (p ↔ q) := by
  constructor
  · intro h
    rw [← bit_eq p,← bit_eq q,h]
  · intro h
    rw [h]

theorem subset (a : Actions Γ R ρ) (ha : SetWord Γ A) :
    Seed.Matches Γ (fun i => Subset.action (ρ i)) A (fun i => (R i).action) := by
  intro β Δ e port hp g h hg hh
  let k := fun z => n (e z)
  have b := a.pull e port hp
  have x := Num.finIndex Δ k
  have act := (ha.pull e port hp).liftFin k
  have l := act.mem (fun z => (ρ (e z.1)).toPerm (g z.1) z.2)
    (((b.table g hg).liftFin k).apply (j := Sigma.snd) x)
  have r := act.mem (fun z => (ρ (e z.1)).toPerm (h z.1) z.2)
    (((b.table h hh).liftFin k).apply (j := Sigma.snd) x)
  apply (bit_forall (q := fun z j =>
    bit ((ρ (e z)).toPerm (g z) j ∈ A (e z)) =
    bit ((ρ (e z)).toPerm (h z) j ∈ A (e z))) b.degree (bit_eq_num l r)).congr
  intro i
  simp only [same,test,Finset.ext_iff]

end GI.RAM.First.Quartic.LabelScheme.Actions
