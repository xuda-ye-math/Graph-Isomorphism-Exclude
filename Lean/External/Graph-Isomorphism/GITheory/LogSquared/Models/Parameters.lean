module

public import GITheory.LogSquared.Models.Fibers

@[expose] public section

/-!
# Enumerating degree, prime and extension exponent before constructing fields
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

structure Parameter where
  m : ℕ
  p : ℕ
  a : ℕ

def Fits (t : ℕ) (b : Parameter) : Prop :=
  20 ≤ b.m ∧ b.p.Prime ∧ 1 ≤ b.a ∧ (b.p^b.a)^(b.m*b.m) ≤ t^64

instance (t : ℕ) (b : Parameter) : Decidable (Fits t b) := by unfold Fits; infer_instance

def width (t : ℕ) := Nat.log 2 (t^64)

def parameters (t : ℕ) : List Parameter :=
  ((List.range (width t + 1)).flatMap fun m =>
    (List.range (t^64 + 1)).flatMap fun p =>
      (List.range (width t + 1)).map fun a => Parameter.mk m p a).filter
        (fun b => decide (Fits t b))

theorem Fits.box {t : ℕ} {b : Parameter} (h : Fits t b) :
    b.m*b.m ≤ width t ∧ b.a ≤ width t ∧ b.p ≤ t^64 := by
  obtain ⟨hm,hp,ha,hv⟩ := h
  have hq : 2 ≤ b.p^b.a := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have he : b.p^b.a ≤ t^64 := (Nat.le_self_pow (by nlinarith) _).trans hv
  exact ⟨Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hq _).trans hv),
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans he),
    (Nat.le_self_pow (by omega) _).trans he⟩

theorem mem_parameters (t : ℕ) (b : Parameter) : b ∈ parameters t ↔ Fits t b := by
  rw [parameters,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨hm,ha,hp⟩ := h.box
  have h₀ := h.1
  exact List.mem_flatMap.mpr ⟨b.m,List.mem_range.mpr (by nlinarith),
    List.mem_flatMap.mpr ⟨b.p,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b.a,List.mem_range.mpr (by omega),rfl⟩⟩⟩

theorem parameter_count (t : ℕ) :
    (parameters t).length ≤ (width t+1)*((t^64+1)*(width t+1)) := by
  unfold parameters
  refine (List.length_filter_le _ _).trans ?_
  refine (batch_size _ _ (n := (t^64+1)*(width t+1)) ?_).trans_eq (by rw [List.length_range])
  intro m _
  refine (batch_size _ _ (n := width t+1) ?_).trans_eq (by rw [List.length_range])
  intro p _
  rw [List.length_map,List.length_range]

omit [Field F] in
theorem Sizes.parameter {m p a : ℕ} (h : Sizes T F m)
    (hp : p.Prime) (ha : 1 ≤ a) (hf : Nat.card F = p^a) :
    ⟨m,p,a⟩ ∈ parameters (Nat.card T) := by
  rw [mem_parameters]
  exact ⟨h.dimension,hp,ha,by simpa only [← hf] using h.matrices⟩

end GI.LogSquared.Models

