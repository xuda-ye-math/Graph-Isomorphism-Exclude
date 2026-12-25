module

public import GIMachine.First.Direct.Mask.Majority

@[expose] public section

/-!
# The order of marked letters in a simple power

The output traverses factors first and letters second. This is the order
of the product equivalence used by the label layer.
-/

noncomputable section

namespace GI.RAM.First.Direct.Mask

open Formula Image
open GI.Simple.Support GI.Tables.Label GI.Tables.Label.Decode

theorem flatten {a v : ℕ} (U : Subgroup (Fin a → Alt v)) [DecidablePred (· ∈ U)] :
    (List.ofFn fun k => List.ofFn fun x => decide (x ∈ active (Marks.piece U k))).flatten =
      List.ofFn fun y => decide (y ∈ Marks.marked U) := by
  rw [List.ofFn_mul]
  congr 2
  funext k
  congr 1
  funext x
  have eq : (⟨k.val * v + x.val, by
      have h := Nat.mul_le_mul_right v k.isLt
      rw [Nat.succ_mul] at h
      omega⟩ : Fin (a*v)) = Columns.tag k x := by
    apply Fin.ext
    change k.val * v + x.val = x.val + v * k.val
    ac_rfl
  rw [eq]
  simp only [Marks.mem_tag]

variable {α : Type} {Γ : Context α} {a v : α → ℕ}
    (U : ∀ i, Subgroup (Fin (a i) → Alt (v i))) [∀ i, DecidablePred (· ∈ U i)]

theorem marked (ha : Num Γ a) (hv : Num Γ v)
    (h : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ (k : ∀ b, Fin (a (e b))) (x y z : ∀ b, Fin (v (e b))),
        Num Δ (fun b => (k b).val) → Num Δ (fun b => (x b).val) →
        Num Δ (fun b => (y b).val) → Num Δ (fun b => (z b).val) →
        Num Δ (fun b => bit (triple (Marks.piece (U (e b)) (k b)) (x b) (y b) (z b)))) :
    Word Γ (fun i => List.ofFn fun y => decide (y ∈ Marks.marked (U i))) := by
  let i₁ := Γ.bindFin a
  let n₁ := fun x : Σ i, Fin (a i) => v x.1
  let i₂ := i₁.bindFin n₁
  let n₂ := fun x : Σ i, Fin (n₁ i) => n₁ x.1
  let i₃ := i₂.bindFin n₂
  let n₃ := fun x : Σ i, Fin (n₂ i) => n₂ x.1
  let i₄ := i₃.bindFin n₃
  have hk := (((Num.finIndex Γ a).liftFin n₁).liftFin n₂).liftFin n₃
  have hy := ((Num.finIndex i₁ n₁).liftFin n₂).liftFin n₃
  have hx := (Num.finIndex i₂ n₂).liftFin n₃
  have hz := Num.finIndex i₃ n₃
  have t := h (Δ := i₄) (fun z => z.1.1.1.1)
    ⟨fun j => some (some (some (some j))), fun _ _ => rfl⟩
    (fun z => z.1.1.1.2) (fun z => z.1.2) (fun z => z.1.1.2) Sigma.snd hk hx hy hz
  have col := letters (Γ := i₁) (v := n₁)
    (fun z => Marks.piece (U z.1) z.2) (hv.liftFin a) t
  exact (Word.tabulateFin ha (f := fun i k =>
    List.ofFn fun x => decide (x ∈ active (Marks.piece (U i) k))) col).congr
    (fun i => flatten (U i))

end GI.RAM.First.Direct.Mask
