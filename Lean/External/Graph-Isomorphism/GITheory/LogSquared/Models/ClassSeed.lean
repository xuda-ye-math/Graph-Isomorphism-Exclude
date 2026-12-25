module

public import GITheory.LogSquared.Models.Seeds

@[expose] public section

/-!
# The class extension bound supplies a polynomial tuple search
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Simple

variable [Finite T] [IsSimpleGroup T]

theorem paired_seed (h : PairedLinear.{0,0} T 4) : Seeded T := by
  obtain ⟨k,_,F,Z,_,_,_,_,_,σ,G,q,hg,hq,hk,hz⟩ := h
  let f := (block (ι := Pair k) σ Z).codRestrict G hg
  have hf : Function.Injective f :=
    fun _ _ he => block_injective σ (congrArg Subtype.val he)
  obtain ⟨E,_,_,p,hp,he⟩ := extension F k
  let a := q.comp (f.comp p)
  have ha : a ≠ 1 := by
    intro hh
    exact root_ne (f.comp p) (hf.comp hp) q hk (show (0 : Fin 2) ≠ 1 by decide)
      (show a _ = 1 from DFunLike.congr_fun hh _)
  have hv : Nat.card (Space (Pair k) F Z) ≤ Nat.card E ^ 8 := by
    rw [he]
    exact space_bound hz
  have hij : (Sum.inl 0 : Pair k) ≠ Sum.inr 0 := by simp
  obtain ⟨v,ℓ,hr⟩ := block_rank (Z := Z) σ hij
  have hx := root_ne f hf q hk hij
  have hh := Simple.LowRank.order_class G.subtype Subtype.val_injective q hq a ha hv
    _ hx le_rfl (show Simple.LowRank G.subtype _ 2 from ⟨v,ℓ,hr⟩)
  obtain ⟨r,hgen,hlen⟩ := LinearRoot.generators (E := E)
  obtain ⟨s,hs,hgs,hb⟩ := (indexPays_of_class a hh.1).extend hx
    (mt MonoidHom.range_eq_bot_iff.mp ha) hgen
  exact ⟨r.map a,_,s,hgs,by rw [List.length_map, hlen]; decide,hs,hb⟩

omit [IsSimpleGroup T] in
theorem root_cheap [Nontrivial T] (h : BoundedRoot.{0,0} T 128) : Cheap T := by
  intro d hd
  exact (h.order hd).trans (Nat.pow_le_pow_right (by have := hd.two_le; omega)
    ((by decide : 2*128 ≤ 2*248^2).trans (le_max_left _ _)))

theorem classical_seed (h : ClassicalFamily T) (hc : ¬ Cheap T) : Seeded T := by
  rcases h with hl|hs|hu|ho
  · exact linear_seed hl
  · obtain ⟨r,hg,hr⟩ := hs.four
    exact short_seed hg (by omega)
  · exact paired_seed (hu.root_or_paired.resolve_left (fun hb =>
      hc (fun {_} hd => root_cheap hb hd)))
  exact paired_seed (ho.root_or_paired.resolve_left (fun hb =>
    hc (fun {_} hd => root_cheap hb hd)))

theorem models_and_seed [Group.IsPerfect T] (h : CFSG)
    (ha : ¬ NaturalAlternating T) : Cheap T ∨ (Large T ∧ Seeded T) := by
  by_cases hc : Cheap T
  · exact Or.inl hc
  refine Or.inr ⟨(families h ha).resolve_left hc, ?_⟩
  rcases h.alternatives T with (hn | hg | he) | hs
  · exact (ha hn).elim
  · exact classical_seed hg hc
  · exact (hc (fun {_} hd => exceptional he hd)).elim
  · exact (hc (fun {_} hd => sporadic hs hd)).elim

end GI.LogSquared.Models

