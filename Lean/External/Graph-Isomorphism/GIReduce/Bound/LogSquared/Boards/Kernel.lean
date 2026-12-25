module

public import GIReduce.Bound.LogSquared.Boards.Inner

@[expose] public section

/-!
# The exact pointwise kernel on each compressed row
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H) [DecidableEq I]

def Inner : Prop :=
  ∀ x : B, ∃ g : H, (∀ i, S.action.rows g i = i) ∧ S.action.act g = MulAut.conj x

variable (hi : Inner S) (i : I) (g : B)
    (hg : ∀ p : (F i).Mark, Keep S ⟨i,p⟩ → (F i).marked g p = p)
    (a : (F i).Index)

include hi hg in
theorem regular (h : letters ((F i).Atom a) < 9) (v : (F i).W) :
    (F i).proj a (MulAut.conjNormal g v) = (F i).proj a v := by
  obtain ⟨x,hx,hp⟩ := has_single S ⟨i,a⟩ h
  change Keep S ⟨i,symbol (F i) a h x⟩ at hp
  have ha : (F i).move g a = a := congrArg Sigma.fst (hg _ hp)
  obtain ⟨e,he⟩ := (F i).fixed_iso g a ha
  rw [← he]
  apply Marks.rigid e hx
  intro t
  obtain ⟨w,rfl⟩ := (F i).factors.onto a t
  obtain ⟨y,hr,hy⟩ := hi w.val
  have hk := forward S _ y hp
  change Keep S (send S y _) at hk
  rw [send_inner S y i (hr i) w.val hy,inner] at hk
  obtain ⟨z,hz⟩ := (F i).factors.onto a (MulAut.conj ((F i).proj a w) x)
  have ht := unchanged (F i) g _ (hg _ hk) z
  rw [signal,signal] at ht
  exact (congrArg e hz.symm).trans ((he z).trans (ht.mpr hz))

include hg in
theorem large (h : 9 ≤ letters ((F i).Atom a)) (v : (F i).W) :
    (F i).proj a (MulAut.conjNormal g v) = (F i).proj a v := by
  let D := F i
  have hp (t : (D.alphabet a).Index) : Keep S ⟨i,a,t⟩ := natural S _ h
  let t : (D.alphabet a).Index := ⟨0,(D.alphabet a).positive⟩
  have ha : D.move g a = a := congrArg Sigma.fst (hg _ (hp t))
  obtain ⟨e,he⟩ := D.fixed_iso g a ha
  have heq : (D.alphabet a).perm e = 1 := by
    apply Equiv.ext
    intro l
    apply (D.alphabet a).nodup.injective_get
    rw [Alphabet.get_perm]
    ext t
    obtain ⟨v,rfl⟩ := e.surjective t
    obtain ⟨u,rfl⟩ := D.factors.onto a v
    refine (Finset.mem_map' e.toEquiv.toEmbedding).trans ?_
    rw [he]
    exact (unchanged D g _ (hg _ (hp l)) u).symm
  have hid : e = 1 := (D.alphabet a).faithful (heq.trans (map_one _).symm)
  exact (he v).symm.trans (congrArg (fun f : MulAut _ => f (D.proj a v)) hid)

include hi in
theorem kernel :
    (∀ p : (F i).Mark, Keep S ⟨i,p⟩ → (F i).marked g p = p) ↔ (F i).marked g = 1 := by
  refine ⟨fun hf => ((F i).marked_iff g).mpr ?_,fun he p _ => by rw [he,Equiv.Perm.one_apply]⟩
  intro a
  rcases lt_or_ge (letters ((F i).Atom a)) 9 with h|h
  · exact regular S hi i g hf a h
  exact large S i g hf a h

end GI.LogSquared.Boards
end
