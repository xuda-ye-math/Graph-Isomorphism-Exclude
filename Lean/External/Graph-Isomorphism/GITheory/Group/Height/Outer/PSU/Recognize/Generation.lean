module

public import GITheory.Group.Height.Outer.PSU.Recognize.Reach
public import GITheory.Group.Height.Outer.PSU.Cover.Lines
public import GITheory.Group.Height.Outer.PSU.Matrix.Kernel

@[expose] public section

/-!
# Generation of a simple unitary image by translations and a Weyl element

Any subgroup containing these elements contains every conjugate of
the root group, by the isotropic line calculation. Its normal core is
therefore nontrivial, and simplicity finishes the proof.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

variable {T : Type*} [Group T] (q : SU ι F →* T)

theorem root_core (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F))
    {z δ : F} (hz : star z ≠ z) (hd : δ ≠ 0) (hs : star δ = -δ)
    {L : Subgroup T} (ht : translations q ≤ L) (hw : q (weyl ι δ hd hs) ∈ L) :
    root q ≤ L.normalCore := by
  have hL : H ι F ≤ L.comap q := Subgroup.map_le_iff_le_comap.mp
    ((map_H q).le.trans ht)
  intro x hx t
  obtain ⟨g,rfl⟩ := hq t
  have hi : form (g.val (0,0,1)) (g.val (0,0,1)) = 0 := by
    rw [preserve]
    simp [form]
  have hn : g.val (0,0,1) ≠ 0 := (map_ne_zero_iff _ g.val.injective).mpr (by simp)
  obtain ⟨k,hk',c,hc,he⟩ := Recognize.reachable hz hd hs hL hw hi hn
  have hm : q g * x * (q g)⁻¹ ∈ (root q).map (MulAut.conj (q g)).toMonoidHom :=
    ⟨x,hx,rfl⟩
  rw [(conj_root_eq_iff q hk hz g k).mpr ⟨c,hc,he⟩] at hm
  obtain ⟨y,hy,he'⟩ := hm
  rw [← he']
  exact L.mul_mem (L.mul_mem (show q k ∈ L from hk') (ht (root_le_translations q hy)))
    (L.inv_mem hk')

variable [IsSimpleGroup T]

theorem generates (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F))
    {z δ : F} (hz : star z ≠ z) (hd : δ ≠ 0) (hs : star δ = -δ)
    {L : Subgroup T} (ht : translations q ≤ L) (hw : q (weyl ι δ hd hs) ∈ L) : L = ⊤ := by
  have hr := root_core q hq hk hz hd hs ht hw
  have hn : L.normalCore ≠ ⊥ := by
    intro hb
    let g := shift (0 : ι → F) δ (Recognize.skew_admissible hs)
    have hg : q g ∈ root q := ⟨δ,_,rfl⟩
    have he : q g = 1 := Subgroup.mem_bot.mp (hb ▸ hr hg)
    have hge : g = 1 := central_translation hz ((mem_H g).mpr ⟨0,δ,_,rfl⟩) (hk he)
    exact hd (shift_eq_one_iff.mp hge).2
  have he := (Subgroup.normalCore_normal L).eq_bot_or_eq_top.resolve_left hn
  exact top_unique (he ▸ L.normalCore_le)

theorem aut_ext (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F))
    {z δ : F} (hz : star z ≠ z) (hd : δ ≠ 0) (hs : star δ = -δ)
    {a b : MulAut T} (h : ∀ x z h, a (q (shift x z h)) = b (q (shift x z h)))
    (hw : a (q (weyl ι δ hd hs)) = b (q (weyl ι δ hd hs))) : a = b := by
  let L := a.toMonoidHom.eqLocus b.toMonoidHom
  have ht : translations q ≤ L := by
    rintro _ ⟨x,t,hx,rfl⟩
    exact h x t hx
  have he := generates q hq hk hz hd hs ht hw
  exact MulEquiv.ext (fun x => show x ∈ L from he.symm ▸ Subgroup.mem_top x)

end GI.Height.OuterBudget.Unitary
