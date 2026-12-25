module

public import Isomorphism.LogSquared.LightRAM.Source

@[expose] public section

/-! # Read all current masks and widths from the original action -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}
    {s : ∀ i, Source (x i)}

structure Access (Γ : Context α) {x : α → Job} (s : ∀ i, Source (x i)) : Prop where
  count : Num Γ (fun i => (s i).original.n)
  parameter : Num Γ (fun i => (x i).B.t)
  scale : Num Γ (fun i => (x i).A.W.s.d)
  width : Selector.Values Γ (fun i => (s i).original) (fun i => (x i).A.width)
  marks : Selector.Values Γ (fun i => (s i).original)
    (fun i j => ((x i).B.v ((x i).A.anchor j)).val)
  outer : PermList Γ (fun i => (s i).generators.map (s i).perm)
  room : ∃ c, Num Γ c ∧ ∀ i, (x i).reserve ≤ c i

namespace Access

variable (a : Access Γ s)
include a

theorem masks : Num Γ (fun i => 2^(s i).original.n) := by
  obtain ⟨c,hc,le⟩ := a.room
  apply (Cap.capped hc a.count).congr
  intro i
  have he : (s i).original.n = (x i).A.W.D := (x i).A.size
  exact min_eq_right (by rw [he]; exact (x i).masks.trans (le i))

theorem threshold : Num Γ (fun i => 2^(x i).B.t) := by
  obtain ⟨c,hc,le⟩ := a.room
  exact (Cap.capped hc a.parameter).congr (fun i => min_eq_right ((x i).threshold.trans (le i)))

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Access Δ (x := x ∘ e) (fun i => s (e i)) := by
  obtain ⟨c,hc,hc'⟩ := a.room
  exact ⟨a.count.pull e k he,a.parameter.pull e k he,a.scale.pull e k he,
    a.width.pull e k he,a.marks.pull e k he,Word.pull a.outer e k he,
    ⟨_,hc.pull e k he,fun i => hc' (e i)⟩⟩

theorem reframe (z : ∀ i, (x i).Stage) (f : ∀ i, (x i).Coordinates (z i)) :
    Access Γ (x := fun i => (x i).reframe (z i) (f i))
      (fun i => (s i).reframe (z i) (f i)) :=
  ⟨a.count,a.parameter,a.scale,a.width,a.marks,a.outer,a.room⟩

variable (h : Wire Γ x) (tr : ∀ i, (x i).tracked)
include h tr

theorem known : Selector.Known Γ (fun i => ((s i).query (tr i)).toPath) := by
  refine ⟨a.count,h.degree,a.marks,?_,a.width⟩
  apply h.marks.congr
  intro i
  unfold EqualizerRAM.anchors EqualizerRAM.ranks
  change _ = Codec.nat.list.put (List.ofFn
    (((s i).query (tr i)).retained ∘ (board (x i).x).slot))
  rw [List.ofFn_eq_map,← Ordered.listing (board (x i).x).d,List.map_map]

theorem guided : Guided Γ (fun i => (x i).x) := by
  refine Or.inr ⟨fun i => (x i).policy ▸ ?_,?_⟩
  · exact Option.some_ne_none _
  apply (Selector.select (q := fun i => (s i).query (tr i)) (a.known h tr) a.scale
    a.masks a.outer).congr
  exact fun i => congrArg (board (x i).x).code ((s i).seed (tr i))

theorem panel : Panel Γ x := by
  have power : Num Γ (fun i => 2^(x i).N.degree) := by
    apply (Cap.capped a.masks h.degree).congr
    intro i
    exact min_eq_right (Nat.pow_le_pow_right (by decide) ((x i).z.size.trans_eq (x i).A.size.symm))
  exact ⟨⟨⟨⟨h.degree,h.total,power,a.parameter,h.actual,fun i => (s i).good (tr i)⟩,
    a.guided h tr⟩,⟨h.degree,h.width,⟨_,power,fun _ => le_rfl⟩,h.marks⟩⟩,tr⟩

theorem counters : Counters Γ x := ⟨a.room,(a.known h tr).widths⟩

end Access

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
