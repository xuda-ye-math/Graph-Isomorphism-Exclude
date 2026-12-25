module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Chart

@[expose] public section

/-!
# Independent clips and doubled residuals

The pair lies in the common-top group after clipping because each
clipped component has trivial top. The residual denominator imposes
no further relation between the components.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i)) (h : C.Valid q π e)
    (hw : listGroup C.roots = π.ker.comap q)

local notation "D" => chart q C π hw

include h

theorem clip_mem (b : I ⊕ I → Bool) (x : Paired.carrier q π.ker)
    (hx : Double.top π (denote q π x) = 1) :
    let p := Paired.visible q π.ker x
    (C.clip (b ∘ Sum.inl) p.1,C.clip (b ∘ Sum.inr) p.2) ∈ Centers.pairs q π.ker := by
  intro p
  let X : (Double.top π).ker := ⟨denote q π x,hx⟩
  obtain ⟨a,ha,_⟩ := h.clip (b ∘ Sum.inl) p.1 hx
  obtain ⟨c,hc,_⟩ := h.clip (b ∘ Sum.inr) p.2 (Double.right π X).property
  rw [aligned]
  exact ((congrArg π ha).symm.trans a.property).trans
    ((congrArg π hc).symm.trans (show π c.val = 1 from c.property)).symm

theorem denote_clip (b : I ⊕ I → Bool) (x : Paired.carrier q π.ker)
    (hx : Double.top π (denote q π x) = 1) :
    let p := Paired.visible q π.ker x
    (denote q π ((D).clip b x)).val =
      (q (C.clip (b ∘ Sum.inl) p.1),q (C.clip (b ∘ Sum.inr) p.2)) := by
  intro p
  rw [denote_val,Paired.visible_eq]
  exact congrArg (q.prodMap q)
    (Paired.read_enter q π.ker C C.roots hw _ (clip_mem q C π e h b x hx))

theorem clips :
    Clips (denote q π) (Double.top π) (Double.coordinates π e) (D).clip := by
  intro b x hx
  let p := Paired.visible q π.ker x
  let X : (Double.top π).ker := ⟨denote q π x,hx⟩
  obtain ⟨a,ha,ea⟩ := h.clip (b ∘ Sum.inl) p.1 hx
  obtain ⟨c,hc,ec⟩ := h.clip (b ∘ Sum.inr) p.2 (Double.right π X).property
  refine ⟨Double.join π a c,Subtype.ext ?_,?_⟩
  · exact (Prod.ext ha hc).trans (denote_clip q C π e h hw b x hx).symm
  rintro (i|i)
  · exact ea i
  exact ec i

theorem valid :
    (D).Valid (denote q π) (Double.top π) (Double.coordinates π e) where
  top := MonoidHom.ext fun _ => DFunLike.congr_fun h.top _
  onto := onto q π h.onto
  denominator := by
    rw [denote_ker]
    exact Paired.invisible_eq q π.ker C C.roots hw h.denominator
  clip := clips q C π e h hw

variable (N : List H) (hN : listGroup N = (product π e E).comap q)

include hN

omit h in
theorem independent :
    listGroup (productGenerators N N) ≤ Centers.pairs q π.ker := by
  rw [listGroup_product,hN]
  intro x hx
  rw [aligned]
  exact (MonoidHom.mem_ker.mp (product_le π e E hx.1)).trans
    (MonoidHom.mem_ker.mp (product_le π e E hx.2)).symm

omit h in
theorem denominator :
    listGroup (residual q C π hw N) =
      (product (Double.top π) (Double.coordinates π e) (fun j => E (Double.idx j))).comap
        (denote q π) := by
  rw [residual,Paired.pack_eq q π.ker C C.roots hw _ (independent q π e E N hN),
    listGroup_product,hN,Double.product_eq,← Paired.visible_eq]
  rfl

variable [(product π e E).Normal]

theorem cut :
    (D).Cut (denote q π) (Double.top π) (Double.coordinates π e) (residual q C π hw N) :=
  (valid q C π e h hw).product_cut (E := fun j => E (Double.idx j))
    (Double.product_normal π e E) (denominator q C π e E hw N hN)

end GI.Abelian.Preliminary.GeneralPair
