module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Explicit
public import GITheory.Abelian.Preliminary.Double.Product

@[expose] public section

/-!
# A common top and two independent lists of rows

The numbered carrier uses the common top as its alignment test.
Separate masks on the two copies provide the individual row clips.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)

theorem aligned (x : H × H) :
    x ∈ Centers.pairs q π.ker ↔ π (q x.1) = π (q x.2) := by
  rw [Centers.mem_pairs,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

def denote : Paired.carrier q π.ker →* Double.Fiber π :=
  ((q.prodMap q).comp (Paired.visible q π.ker)).codRestrict (Double.Fiber π)
    fun x => (aligned q π _).mp (by rw [Paired.visible_eq]; exact Paired.read_mem q π.ker x)

theorem denote_val (x : Paired.carrier q π.ker) :
    (denote q π x).val = q.prodMap q (Paired.visible q π.ker x) := rfl

theorem onto (hq : Function.Surjective q) : Function.Surjective (denote q π) := by
  rintro ⟨⟨a,b⟩,h⟩
  obtain ⟨a,rfl⟩ := hq a
  obtain ⟨b,rfl⟩ := hq b
  let x : Centers.pairs q π.ker := ⟨(a,b),(aligned q π _).mpr h⟩
  refine ⟨Paired.number q π.ker x,Subtype.ext ?_⟩
  rw [denote_val,Paired.visible_eq,Paired.read_number]
  rfl

theorem denote_ker :
    (denote q π).ker = (q.ker.prod q.ker).comap (Paired.read q π.ker) := by
  ext x
  rw [MonoidHom.mem_ker,Subtype.ext_iff,denote_val,Paired.visible_eq,Prod.ext_iff]
  rfl

variable (hw : listGroup C.roots = π.ker.comap q)

def clip (b : I ⊕ I → Bool) (x : Paired.carrier q π.ker) :=
  let p := Paired.visible q π.ker x
  Paired.enter q π.ker C C.roots hw
    (C.clip (b ∘ Sum.inl) p.1,C.clip (b ∘ Sum.inr) p.2)

def chart : Cover.Chart (Paired.carrier q π.ker) Q (I ⊕ I) (n+n) where
  view := Paired.view q π.ker
  top := C.top.comp ((MonoidHom.fst H H).comp (Paired.visible q π.ker))
  roots := Paired.generators q π.ker C C.roots hw C.roots
  generated := by rw [Paired.generators_eq,C.generated,MonoidHom.comap_ker,Paired.visible_eq]
  invisible := Paired.invisible q π.ker C C.roots hw
  clip := clip q C π hw
  rows := C.rows.map Sum.inl ++ C.rows.map Sum.inr
  complete := by
    rintro (i|i)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,C.complete i,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,C.complete i,rfl⟩)

theorem action : (chart q C π hw).view.ρ.toPerm = (Paired.carrier q π.ker).subtype :=
  Paired.view_action q π.ker

def residual (N : List H) := Paired.pack q π.ker C C.roots hw (productGenerators N N)

theorem residual_length (N : List H) : (residual q C π hw N).length = N.length + N.length := by
  simp only [residual,Paired.pack,productGenerators,List.length_map,List.length_append]

end GI.Abelian.Preliminary.GeneralPair
