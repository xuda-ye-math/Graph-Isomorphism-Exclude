module

public import Isomorphism.LogSquared.MinimalRAM.Separation

@[expose] public section

/-! # Combining independently computed simple components in list order -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open scoped _root_.Classical



variable {G ι : Type} [Group G] {M : Subgroup G} [M.Normal]
    (S : ι → Subgroup M) (f : ι → M)

def Minimal (K : Subgroup M) := ∃ _ : K.Normal, MinimalNormal K

omit [M.Normal] in
theorem away (K : Subgroup M) [K.Normal] (hk : MinimalNormal K)
    (l : List ι) (hl : K ∉ l.map S)
    (hf : ∀ i ∈ l, Minimal (S i) ∧ f i ∈ S i) :
    (l.map f).prod ∈ Subgroup.centralizer (K : Set M) := by
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨hn,hm⟩,hx⟩ := hf i hi
  exact hm.distinct_centralize hk (fun e => hl (List.mem_map.mpr ⟨i,hi,e⟩)) hx

theorem assemble [Finite G] (hm : MinimalNormal M) (na : ¬ IsMulCommutative M)
    (l : List ι) (nd : (l.map S).Nodup)
    (all : ∀ K : Subgroup M, ∀ _ : K.Normal, MinimalNormal K → K ∈ l.map S)
    (y : M) (hf : ∀ i ∈ l, Minimal (S i) ∧ f i ∈ S i ∧
      ∀ z ∈ S i, (f i)⁻¹ * z * f i = y⁻¹ * z * y) :
    (l.map f).prod = y := by
  apply separate hm na
  intro K hn hk z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (all K hn hk)
  have a := (hf i hi).2.2 z hz
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hi
  rw [List.map_append,List.map_cons,List.nodup_append] at nd
  have left : S i ∉ l.map S := fun h => nd.2.2 _ h _ List.mem_cons_self rfl
  have right : S i ∉ r.map S := (List.nodup_cons.mp nd.2.1).1
  have w := away S f _ hk l left (by
    intro j hj
    have p := hf j (List.mem_append_left _ hj)
    exact ⟨p.1,p.2.1⟩)
  have v := away S f _ hk r right (by
    intro j hj
    have p := hf j (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    exact ⟨p.1,p.2.1⟩)
  have c := Subgroup.mem_centralizer_iff.mp w z hz
  have d := Subgroup.mem_centralizer_iff.mp v ((f i)⁻¹ * z * f i)
    (hn.conj_mem' z hz (f i))
  rw [List.map_append,List.map_cons,List.prod_append,List.prod_cons,← a]
  calc
    _ = (r.map f).prod⁻¹ * ((f i)⁻¹ *
        ((l.map f).prod⁻¹ * (z * (l.map f).prod)) * f i) * (r.map f).prod := by group
    _ = _ := by rw [c,inv_mul_cancel_left,mul_assoc _ _ (r.map f).prod,d,inv_mul_cancel_left]

end GI.LogSquared.MinimalRAM
end
