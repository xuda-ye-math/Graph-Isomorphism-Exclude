module

public import GITheory.Group.Height.Restriction

@[expose] public section

/-!
# Closure under subdirect products

No estimate on proper subgroups enters this proof. A family of
surjections with trivial common kernel suffices. Thus the canonical
quotient by the residual can be built before proving subgroup closure.
-/

namespace GI.Height.At

open Function Subgroup

variable {j : ℕ} {G : Type} [Group G] [Finite G]

theorem subdirect {ι : Type} {H : ι → Type} [∀ i, Group (H i)] [∀ i, Finite (H i)]
    (f : ∀ i, G →* H i) (hf : ∀ i, Surjective (f i))
    (hs : ∀ x, (∀ i, f i x = 1) → x = 1) (h : ∀ i, At j (H i)) : At j G := by
  induction j generalizing G ι with
  | zero =>
    apply (zero _).mpr
    suffices ∀ x : G, x = 1 from ⟨fun x y => (this x).trans (this y).symm⟩
    exact fun x => hs x fun i => ((zero _).mp (h i)).elim _ _
  | succ j ih =>
    choose K hn hw using fun i => (succ _ _).mp (h i)
    let F := ⨅ i, (K i).comap (f i)
    have : F.Normal := normal_iInf_normal fun i => (hn i).comap (f i)
    have hle (i) : F ≤ (K i).comap (f i) := iInf_le _ i
    have hd : Detected (j+1) F := by
      intro x hx he
      have hm : ∃ i, f i x.val ≠ 1 := by
        by_contra! hs'
        exact he (Subtype.ext (hs _ hs'))
      obtain ⟨i,hi⟩ := hm
      exact (hw i).restrict (hf i) (hle i) x hx hi
    let q (i) := QuotientGroup.map F (K i) (f i) (hle i)
    have hq (i) : Surjective (q i) := QuotientGroup.map_surjective_of_surjective _ _ _
      (QuotientGroup.mk_surjective.comp (hf i)) _
    have hsep (x : G ⧸ F) (hx : ∀ i, q i x = 1) : x = 1 := by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective F x
      apply (QuotientGroup.eq_one_iff g).mpr
      exact mem_iInf.mpr fun i => (QuotientGroup.eq_one_iff (f i g)).mp (hx i)
    exact (hd.witness (ih q hq hsep (fun i => (hw i).2.1))).at_succ

theorem intersection {ι : Type} (K : ι → Subgroup G) [∀ i, (K i).Normal]
    (h : ∀ i, At j (G ⧸ K i)) :
    let _ := normal_iInf_normal (fun i => (inferInstance : (K i).Normal))
    At j (G ⧸ ⨅ i, K i) := by
  let F := ⨅ i, K i
  have : F.Normal := normal_iInf_normal (fun i => (inferInstance : (K i).Normal))
  have hl (i) : F ≤ (K i).comap (MonoidHom.id G) := iInf_le K i
  let q (i) := QuotientGroup.map F (K i) (MonoidHom.id G) (hl i)
  have hs (i) : Surjective (q i) :=
    QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _
  apply subdirect q hs _ h
  intro x hx
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective F x
  exact (QuotientGroup.eq_one_iff g).mpr
    (mem_iInf.mpr fun i => (QuotientGroup.eq_one_iff g).mp (hx i))

theorem pi {ι : Type} [Finite ι] {H : ι → Type} [∀ i, Group (H i)] [∀ i, Finite (H i)]
    (h : ∀ i, At j (H i)) : At j (∀ i, H i) := by
  classical
  exact subdirect (fun i => Pi.evalMonoidHom H i)
    (fun i y => ⟨Function.update 1 i y,by simp⟩)
    (fun _ hx => funext hx) h

end GI.Height.At


