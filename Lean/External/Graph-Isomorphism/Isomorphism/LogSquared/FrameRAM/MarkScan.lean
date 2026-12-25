module

public import Isomorphism.LogSquared.FrameRAM.MarkRoom

@[expose] public section

/-! # Read the complete roster and test equality of two images of one row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.LogSquared.FrameRAM.Marks

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace Book
open scoped _root_.Classical
variable {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}
    (B : ∀ i, Finset (a i).v.P.I) (t m : ℕ)

theorem Read.scan (h : Read Γ b) {t : α → ℕ} (u : Num Γ t)
    {c : α → ℕ} (bnd : Num Γ c)
    (room : ∀ i, ((b i).vec.rows.length + (b i).dual.rows.length + 1)^(4*t i+m) ≤ c i)
    (hb : Mask Γ a l B) :
    Archive.Visible Γ (fun i => (b i).mark (B i) (t i) m)
      (fun i => (b i).rows (B i) (t i) m) := by
  let n := fun i => ((b i).frames (t i) m).length
  have s := Roster.scan (v := fun i => (b i).vec) (f := fun i => (b i).dual)
    h.primal h.dual (((Num.const Γ 4).mul u).add (Num.const Γ m)) bnd
    (fun i d hd => (Pairs.count _ _ d).trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans (room i)))
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have mask : Mask (Γ.bindFin n) (a ∘ Sigma.fst) (fun z => l z.1) (fun z => B z.1) := by
    intro β Δ e u
    exact hb (e := Sigma.fst ∘ e) ⟨u.port ∘ some,fun k i => u.value (some k) i⟩
  let x := fun z : Σ i, Fin (n i) => ((b z.1).frames (t z.1) m).get z.2
  have c := h.pull inc
  have r := bit_and (c.admit x s.entries (u.weaken inc) m) (c.tags x s.entries (fun z => B z.1) mask)
  have y := s.filter (fun i => keep (v := a i) (B i) (t i) m)
    (r.congr fun _ => congrArg bit (by rw [keep,decide_eq_true_eq]))
  exact Archive.Records.congr y fun i => ((b i).table (B i) (t i) m).symm

theorem Read.sameImage (h : Read Γ b) (deg : Num Γ (fun i => (a i).degree))
    (x : ∀ i, Batch.Index (a i).axes (B i) t m)
    (hx : Word Γ (fun i => (b i).mark (B i) t m (x i)))
    (g u : ∀ i, (a i).H) (hg : Scan.Table Γ (fun i => (a i).act (g i)))
    (hu : Scan.Table Γ (fun i => (a i).act (u i))) :
    Num Γ (fun i => bit ((Batch.onRows (a i).axes (B i) t m).act (x i) (g i) =
      (Batch.onRows (a i).axes (B i) t m).act (x i) (u i))) := by
  have r : Scan.Table Γ (fun i => (a i).act (g i * (u i)⁻¹)) :=
    Word.congr (hg.mul (hu.inv deg) deg) fun i => by simp only [map_mul,map_inv]
  apply (h.fixed (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩
    (fun i => (x i).val) _ hx r).congr
  intro i
  let W := Batch.onRows (a i).axes (B i) t m
  apply congrArg bit
  erw [← Batch.onRows_stabilizer (a i).axes (B i) t m (x i),RightAction.mem_stabilizer,
    RightAction.act_mul]
  apply propext
  constructor
  · intro he
    exact (W.inv_act _ _).symm.trans (congrArg (fun z => W.act z (u i)) he)
  intro he
  rw [he,RightAction.act_inv]

end Book

end Node

end GI.LogSquared.FrameRAM
end
