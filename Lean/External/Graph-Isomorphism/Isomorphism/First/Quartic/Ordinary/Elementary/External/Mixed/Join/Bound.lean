module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.State
public import GIMachine.First.Atom.Probe.Orbit
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Calls

@[expose] public section

/-!
# Size and physical binary intersection within the retained action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

open GI.FiniteAlgebra.Transport GI.Tables.Subset

def limit (n : ℕ) := Atom.Probe.space n (n*n) + (n+1)^2 + 1

theorem length {T : Type} [Group T] {n : ℕ} (φ : T →* Perm n) (hφ : Function.Injective φ)
    (a : Option (GeneratorCoset T)) (ha : BudgetTest.Short a) :
    (Pullback.reply φ a).length ≤ limit n := by
  have hf : Function.Injective (RightAction.ofPerm φ).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact hφ
  have bound := card_le_degree_pow _ hf
  rw [Nat.card_eq_fintype_card (α := Fin n),Fintype.card_fin] at bound
  cases a with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some z =>
    change ((GI.Faithful.Payload.cosetCodec n).put (z.project φ)).length + 1 ≤ _
    apply Nat.succ_le_succ
    change (((Codec.permutation n).list.put (z.generators.map φ)) ++
      (Codec.permutation n).put (φ z.rep)).length ≤ _
    rw [List.length_append]
    have small := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp ((ha z rfl).trans bound)
    exact Nat.add_le_add (Atom.Probe.list_size _ (by rw [List.length_map]; exact small))
      (GI.Tables.Size.permutation le_rfl _)

variable {α : Type} {Γ : Formula.Context α} {b : α → Batch}

theorem limit_num {n : α → ℕ} (w : Num Γ n) : Num Γ (fun i => limit (n i)) := by
  have p := w.add (Num.const _ 1)
  exact ((Atom.Probe.space_num w (w.mul w)).add
    ((p.mul p).congr fun _ => (pow_two _).symm)).add (Num.const _ 1)

theorem intersect (h : Surface Γ b) (u v : ∀ i, item (b i))
    (hu : Word Γ (fun i => Pullback.reply (reader (b i)) (u i)))
    (hv : Word Γ (fun i => Pullback.reply (reader (b i)) (v i))) :
    Word Γ (fun i => Pullback.reply (reader (b i))
      ((meet (u i) (v i)).run (projected (b i)))) := by
  let q := fun i => Coupling.Pair.mk ((u i).getD ⟨[],1⟩) ((v i).getD ⟨[],1⟩)
  have child := h.visible.child (fun i => (b i).i) h.shown
  have both := EqualizerRAM.projectedIntersection (fun i => (b i).x.N)
    (fun i => (b i).x.B.v) (fun i => (b i).x.a.C) (fun i => (b i).i)
    child q (Pullback.content (fun i => reader (b i)) u child.degree hu)
    (Pullback.content (fun i => reader (b i)) v child.degree hv)
  apply (hu.iteTop (hv.iteTop both (Word.bit _ false)) (Word.bit _ false)).congr
  intro i
  dsimp only [q]
  cases (u i) <;> cases (v i) <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
