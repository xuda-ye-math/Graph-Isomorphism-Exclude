module

public import GIReduce.Algebra.Finite.Kernel
public import Mathlib.Data.List.Induction

@[expose] public section

/-!
# The order of rows after first-pivot elimination

On each prefix, every discarded direction is represented by a row
which has become zero. Any map annihilating those rows sees the same
values on the whole prefix before and after projection. This property
survives composition. Together with the final span, it determines
every output row, even for a redundant input list.
-/

namespace GI.FiniteAlgebra.Pivots

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Ordered (xs : List V) (T : V →ₗ[K] V) : Prop :=
  ∀ l r, xs = l ++ r → ∀ U : V →ₗ[K] V,
    (∀ y ∈ l, T y = 0 → U y = 0) → ∀ y ∈ l, U (T y) = U y

variable {xs : List V} {T S : V →ₗ[K] V}

theorem Ordered.comp (h : Ordered xs T) (g : Ordered (xs.map T) S) :
    Ordered xs (S.comp T) := by
  intro l r e U hu y hy
  have ht := h l r e U (fun z hz h0 => hu z hz (by rw [LinearMap.comp_apply,h0,map_zero]))
  have hs := g (l.map T) (r.map T) (by rw [e,List.map_append]) U
  have hm : ∀ z ∈ l.map T, S z = 0 → U z = 0 := by
    intro z hz h0
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact (ht w hw).trans (hu w hw h0)
  exact (hs hm _ (List.mem_map_of_mem hy)).trans (ht _ hy)

theorem Ordered.unique (h : Ordered xs T) (g : Ordered xs S)
    (ht : ∀ x ∈ xs, T (S x) = S x) (hs : ∀ x ∈ xs, S (T x) = T x) :
    xs.map T = xs.map S := by
  have step (l : List V) : ∀ r, xs = l ++ r → ∀ y ∈ l, T y = S y := by
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l x ih =>
      intro r e y hy
      have prev := ih (x :: r) (by rw [e,List.append_assoc]; rfl)
      rcases List.mem_append.mp hy with hy|hy
      · exact prev y hy
      obtain rfl := List.mem_singleton.mp hy
      have hx : y ∈ xs := e.symm ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      by_cases hy : S y = 0
      · have hu : ∀ v ∈ l ++ [y], T v = 0 → S v = 0 := by
          intro v hv he
          rcases List.mem_append.mp hv with hv|hv
          · exact (prev v hv).symm.trans he
          rwa [List.mem_singleton.mp hv]
        exact (hs y hx).symm.trans (h _ _ e S hu y (List.mem_append_right _ List.mem_cons_self))
      have hu : ∀ v ∈ l ++ [y], S v = 0 → T v = 0 := by
        intro v hv he
        rcases List.mem_append.mp hv with hv|hv
        · exact (prev v hv).trans he
        exact False.elim (hy ((List.mem_singleton.mp hv) ▸ he))
      exact (g _ _ e T hu y (List.mem_append_right _ List.mem_cons_self)).symm.trans (ht y hx)
  exact List.map_congr_left (step xs [] (List.append_nil xs).symm)

variable [DecidableEq K]

private theorem one (f : V →ₗ[K] K) (xs : List V) :
    ∃ T : V →ₗ[K] V, projectRows f xs = xs.map T ∧ Ordered xs T ∧
      ∀ y, f y = 0 → T y = y := by
  unfold projectRows
  split
  next =>
    exact ⟨LinearMap.id, (List.map_id _).symm,fun _ _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩
  next x hx =>
    have hfx := List.find?_some hx
    simp only [decide_eq_true_eq] at hfx
    let T : V →ₗ[K] V := LinearMap.id - f.smulRight ((f x)⁻¹ • x)
    have eq (y : V) : T y = y - f y • (f x)⁻¹ • x := rfl
    have hfix (y : V) (hy : f y = 0) : T y = y := by rw [eq,hy,zero_smul,sub_zero]
    refine ⟨T,rfl,?_,hfix⟩
    intro l r e U hu y hy
    by_cases hn : f y = 0
    · rw [hfix y hn]
    have hxl : x ∈ l := by
      rw [e,List.find?_append] at hx
      cases he : l.find? (fun z => decide (f z ≠ 0)) with
      | none => exact False.elim (List.find?_eq_none.mp he y hy (decide_eq_true hn))
      | some z =>
        rw [he] at hx
        obtain rfl := Option.some.inj hx
        exact List.mem_of_find?_eq_some he
    have hux := hu x hxl (by rw [eq,smul_inv_smul₀ hfx,sub_self])
    rw [eq,map_sub,map_smul,map_smul,hux,smul_zero,smul_zero,sub_zero]

private theorem many (fs : List (V →ₗ[K] K)) (xs : List V) :
    ∃ T : V →ₗ[K] V, kernelRows xs (fs.map fun (f : V →ₗ[K] K) => ⇑f) = xs.map T ∧ Ordered xs T ∧
      ∀ y, (∀ f ∈ fs, f y = 0) → T y = y := by
  induction fs generalizing xs with
  | nil => exact ⟨LinearMap.id,(List.map_id _).symm,fun _ _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨T,ht,h,hfix⟩ := one f xs
    obtain ⟨S,hs,g,gfix⟩ := ih (xs.map T)
    refine ⟨S.comp T,?_,h.comp g,?_⟩
    · rw [List.map_cons,kernelRows,ht,hs,List.map_map]
      rfl
    intro y hy
    rw [LinearMap.comp_apply,hfix y (hy f List.mem_cons_self)]
    exact gfix y (fun c hc => hy c (List.mem_cons_of_mem _ hc))

theorem equal (xs : List V) (fs gs : List (V →ₗ[K] K))
    (h : rowSpan K (kernelRows xs (fs.map fun (f : V →ₗ[K] K) => ⇑f)) =
         rowSpan K (kernelRows xs (gs.map fun (f : V →ₗ[K] K) => ⇑f))) :
    kernelRows xs (fs.map fun (f : V →ₗ[K] K) => ⇑f) = kernelRows xs (gs.map fun (f : V →ₗ[K] K) => ⇑f) := by
  have kills (ts : List (V →ₗ[K] K)) (x : V)
      (hx : x ∈ rowSpan K (kernelRows xs (ts.map fun (f : V →ₗ[K] K) => ⇑f))) : ∀ f ∈ ts, f x = 0 := by
    have ht : ∀ f ∈ ts.map (fun (t : V →ₗ[K] K) => ⇑t), LinearOnSpace ⊤ f := by
      intro f hf
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
      exact ⟨t.comp (Submodule.subtype ⊤),fun _ _ => rfl⟩
    exact fun f hf => ((kernelRows_correct ht le_top _).mp hx).2 _ (List.mem_map_of_mem hf)
  obtain ⟨T,ht,ot,ft⟩ := many fs xs
  obtain ⟨S,hs,os,gs'⟩ := many gs xs
  rw [ht,hs]
  apply ot.unique os
  · intro x hx
    exact ft _ (kills _ _ (by rw [h,hs]; exact row_mem (List.mem_map_of_mem hx)))
  intro x hx
  exact gs' _ (kills _ _ (by rw [← h,ht]; exact row_mem (List.mem_map_of_mem hx)))

end GI.FiniteAlgebra.Pivots
