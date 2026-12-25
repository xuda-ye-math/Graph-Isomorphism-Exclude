module

public import GIReduce.Bound.Ordinary.Enlarge.Small.TagSplit

@[expose] public section

/-!
# Two rows control a whole part of the next ball

Select the first row owned by the requested part. The root
controls the old ball by linkage. The selected row then controls
every new row with the same owner. Empty parts need no test.
-/

namespace GI.Faithful.Linked.Input.CompactRows

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    (C : t.CompactRows a)

variable (A : Parts t.S.rows (Fin l)) (i : Fin k) (u : ℕ) (z : GeneratorCoset (t.S.isotropy i))
    (p : Fin l)

def owned := (A.ball i (u+1)).filter (fun j => A.owner (A.ball i u) j = p)

def sample :=
  if h : (owned A i u p).Nonempty then (owned A i u p).min' h else i

theorem owns (j : Fin k) (hj : j ∈ A.ball i (u+1)) (he : A.owner (A.ball i u) j = p) :
    A.owner (A.ball i u) (sample A i u p) = p := by
  have h : (owned A i u p).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,he⟩⟩
  rw [sample,dite_eq_left h]
  exact (Finset.mem_filter.mp ((owned A i u p).min'_mem h)).2

theorem two_rows (L : Linkage (S := t.S) A t.source) (hz : t.screen A i u z = true)
    (g : t.groupAt i z) (hr : C.action i g.val.val = 1)
    (hp : C.action (sample A i u p) g.val.val = 1) :
    ∀ x ∈ (A.stage t.S i u (t.groupAt i z)).fiber p, t.S.points.act x g.val.val = x := by
  have h := C.trivial g.val.val
  have hf := (C.silent i _).mp hr
  have hs := (L.trivial _ _ h).mpr ((C.silent _ _).mp hp)
    _ (A.owner_meets (A.ball i u) _)
  have h0 := L.silent_ball i u h hf
    (A.preserved t.S i u t.source ((t.screen_iff A i u z).mp hz).2 g hf)
  rintro x ⟨j,hj,he,hx⟩
  apply (L.trivial j _ h).mp _ x hx
  intro q hq
  rcases A.old_or_owner hj hq with hq' | hq'
  · exact h0 q hq'
  rw [hq',he,← owns A i u p j hj he]
  exact hs

end GI.Faithful.Linked.Input.CompactRows
