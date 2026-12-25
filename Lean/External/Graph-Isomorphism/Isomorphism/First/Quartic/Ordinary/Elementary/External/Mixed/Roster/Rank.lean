module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Context

@[expose] public section

/-!
# Ranks in the supplied position order and in each local list
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

theorem equal {a b : α → ℕ} (l : Num Γ a) (r : Num Γ b) :
    Num Γ (fun i => bit (a i = b i)) :=
  (l.iteEq r (Num.const Γ 1) (Num.const Γ 0)).congr fun _ => by simp [bit]

theorem rank {X : α → Type} [∀ i, DecidableEq (X i)]
    {l : ∀ i, List (X i)} {z : ∀ i, X i} (h : At Γ l z)
    (nd : ∀ i, (l i).Nodup) : Num Γ (fun i => (l i).idxOf (z i)) := by
  obtain ⟨j,hj,r⟩ := h
  apply hj.congr
  intro i
  rw [← r i,List.get_idxOf (nd i)]

theorem locate {X : α → Type} [∀ i, DecidableEq (X i)]
    {l : ∀ i, List (X i)} {z : ∀ i, X i}
    (h : Num Γ (fun i => (l i).idxOf (z i))) (mem : ∀ i, z i ∈ l i) :
    At Γ l z :=
  ⟨fun i => ⟨_,List.idxOf_lt_length_of_mem (mem i)⟩,h,
    fun i => List.idxOf_get (List.idxOf_lt_length_of_mem (mem i))⟩

abbrev pos (z : Cell) := Ordered.number z.R.positionsDomain

theorem site {z : ∀ i, (x i).X} : Site Γ x z ↔ Num Γ (fun i => (pos (x i) (z i)).val) :=
  ⟨fun h => rank h (fun i => (x i).D.distinct),fun h => locate h (fun i => (x i).D.complete _)⟩

theorem sameSite {a b : ∀ i, (x i).X} (ha : Site Γ x a) (hb : Site Γ x b) :
    Num Γ (fun i => bit (a i = b i)) := by
  apply (equal (site.mp ha) (site.mp hb)).congr
  intro i
  rw [Fin.val_inj,(pos (x i)).injective.eq_iff]

theorem distinct (z : Cell) (a : z.X) : (values z a).Nodup :=
  (z.distinct a).map Subtype.val_injective

abbrev row (z : Cell) (p : z.Y.Point) := (values z p.val.1).idxOf p.val.2

theorem mem (z : Cell) (p : z.Y.Point) : p.val.2 ∈ values z p.val.1 :=
  List.mem_map.mpr ⟨⟨_,p.property⟩,z.D.full _ _,rfl⟩

theorem entry {p : ∀ i, (x i).Y.Point} :
    Entry Γ x (fun i => (p i).val.1) (fun i => (p i).val.2) ↔
      Num Γ (fun i => row (x i) (p i)) :=
  ⟨fun h => rank h (fun i => distinct (x i) _),fun h => locate h (fun i => mem (x i) _)⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
