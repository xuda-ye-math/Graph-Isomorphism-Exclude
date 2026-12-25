module

public import GIReduce.Bound.LogSquared.Marks.Move

@[expose] public section

/-!
# Preserving the exact marked kernel

A regular fiber contains every inner conjugate of one nonidentity
element. These elements generate the simple group. On a natural
fiber we keep all the original symbols.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem rigid {T : Type} [Group T] [IsSimpleGroup T] (e : MulAut T)
    {x : T} (hx : x ≠ 1) (he : ∀ t, e (MulAut.conj t x) = MulAut.conj t x) :
    ∀ t, e t = t := by
  have hn : Subgroup.normalClosure ({x} : Set T) = ⊤ := by
    apply Subgroup.normalClosure_normal.eq_bot_or_eq_top.resolve_left
    intro hbot
    have hm := Subgroup.subset_normalClosure (Set.mem_singleton x)
    rw [hbot] at hm
    exact hx hm
  have hu : (⊤ : Subgroup T) ≤ e.toMonoidHom.eqLocus (MonoidHom.id T) := by
    rw [← hn]
    apply (Subgroup.closure_le _).mpr
    intro y hy
    obtain ⟨z,hz,hzy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain rfl : z = x := hz
    obtain ⟨t,rfl⟩ := isConj_iff.mp hzy
    exact he t
  exact fun t => hu (Subgroup.mem_top t)

variable (a : F.Active b) (g : j.cover.group)

theorem unchanged (p : F.Mark b) (hp : F.marked b g p = p) (v : F.Total) :
    MulAut.conjNormal g v ∈ F.signal b p ↔ v ∈ F.signal b p := by
  have he : F.shift b g p = p := hp
  have ht := F.signal_shift b g p v
  rwa [he] at ht

variable (hg : ∀ p, Keep F b p → p.1 = a → F.marked b g p = p)
include hg

theorem small_kernel (h : letters (F.Atom a.val) < 9) (v : F.Total) :
    F.axisMap a.val (MulAut.conjNormal g v) = F.axisMap a.val v := by
  obtain ⟨x,hx,hp⟩ := has_single F b a h
  have ha : F.axisMove g a.val = a.val :=
    congrArg (fun p : F.Mark b => p.1.val) (hg _ hp rfl)
  obtain ⟨e,he⟩ := F.fixed_axis g a.val ha
  rw [← he]
  apply rigid e hx
  intro t
  obtain ⟨w,rfl⟩ := F.axis_onto a.val t
  have hk := forward F b _ w.val hp
  rw [inner] at hk
  obtain ⟨z,hz⟩ := F.axis_onto a.val (MulAut.conj (F.axisMap a.val w) x)
  have ht := unchanged F b g _ (hg _ hk rfl) z
  rw [signal,signal] at ht
  exact (congrArg e hz.symm).trans ((he z).trans (ht.mpr hz))

theorem large_kernel (h : 9 ≤ letters (F.Atom a.val)) (w : F.Total) :
    F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w := by
  have hp (i : (F.alphabet a.val).Index) : Keep F b ⟨a,i⟩ := natural F b _ h
  let i : (F.alphabet a.val).Index := ⟨0,(F.alphabet a.val).positive⟩
  have hx : F.axisMove g a.val = a.val :=
    congrArg (fun p : F.Mark b => p.1.val) (hg _ (hp i) rfl)
  obtain ⟨e,he⟩ := F.fixed_axis g a.val hx
  have heq : (F.alphabet a.val).perm e = 1 := by
    apply Equiv.ext
    intro l
    apply (F.alphabet a.val).nodup.injective_get
    rw [Alphabet.get_perm]
    ext t
    obtain ⟨v,rfl⟩ := e.surjective t
    obtain ⟨u,rfl⟩ := F.axis_onto a.val v
    refine (Finset.mem_map' e.toEquiv.toEmbedding).trans ?_
    rw [he]
    exact (unchanged F b g _ (hg _ (hp l) rfl) u).symm
  have he1 : e = 1 := (F.alphabet a.val).faithful (heq.trans (map_one _).symm)
  exact (he w).symm.trans (congrArg (fun f : MulAut _ => f (F.axisMap a.val w)) he1)

theorem coordinate (v : F.Total) :
    F.axisMap a.val (MulAut.conjNormal g v) = F.axisMap a.val v := by
  rcases lt_or_ge (letters (F.Atom a.val)) 9 with h|h
  · exact small_kernel F b a g hg h v
  exact large_kernel F b a g hg h v

omit hg in
theorem all_fixed (hf : ∀ p, Keep F b p → F.marked b g p = p) : F.marked b g = 1 :=
  F.fix_marks b g fun y v _ => coordinate F b y g (fun p hp _ => hf p hp) v

end GI.LogSquared.Marks
end
