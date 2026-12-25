module

public import GIReduce.Bound.Height.Align.Leftover

@[expose] public section

/-!
# From agreement modulo a slice to the upper intersection

Read the only wreath coordinate in both entries. The resulting pairs
specify the required common projected coset. Project once and adjoin
the whole slice to return its full preimage on the original cover.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Linked GI.Tables

private theorem pair_base_image {G H : Type} [Group G] [Group H] (p : G →* H)
    (X Y : Set G) :
    ((Pair.base G).prodMap (Pair.base G)) ''
      pairedSet (Wreath.map (Fin 1) p) (Pair.embed G '' X) (Pair.embed G '' Y) =
      pairedSet p X Y := by
  ext u
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
    have hx : Pair.base G a ∈ X := by
      obtain ⟨x,hx,h⟩ := ha
      exact (show Pair.base G a = x from congrArg (Pair.base G) h.symm).symm ▸ hx
    have hy : Pair.base G b ∈ Y := by
      obtain ⟨y,hy,h⟩ := hb
      exact (show Pair.base G b = y from congrArg (Pair.base G) h.symm).symm ▸ hy
    exact ⟨hx,hy,congrArg (Pair.base H) he⟩
  rintro ⟨hx,hy,he⟩
  exact ⟨(Pair.embed G u.1,Pair.embed G u.2),
    ⟨⟨_,hx,rfl⟩,⟨_,hy,rfl⟩,congrArg (Pair.embed H) he⟩,rfl⟩

variable {d : ℕ} (j : Internal d) (hd : 5 ≤ d) (z : (j.single hd).Pairs)
    (B : Slice j.base) (hb : j.cover.denominator ≤ B.group)

def singleRead : PairedAnswer j :=
  z.answer.map (GeneratorCoset.project
    ((Pair.base j.cover.group).prodMap (Pair.base j.cover.group)))

theorem singleRead_exact (hz : (j.single hd).Valid B z) :
    values (singleRead j hd z) = pairedSet B.pairMap j.left.solutions j.right.solutions := by
  have he : values z.answer =
      pairedSet (Wreath.map (Fin 1) B.pairMap)
        (j.left.project (Pair.embed _)).solutions (j.right.project (Pair.embed _)).solutions :=
    Set.ext hz
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct] at he
  have hp := projected_solutions
    ((Pair.base j.cover.group).prodMap (Pair.base j.cover.group)) z.answer
  exact hp.trans ((congrArg _ he).trans (pair_base_image B.pairMap _ _))

def raisePairs (a : PairedAnswer j) : j.Reply :=
  Tables.shrink j.numbered (a.map (fun y =>
    Adjust.enlarge B.gens (y.project (MonoidHom.fst j.cover.group j.cover.group))))

theorem raisePairs_short (a : PairedAnswer j) : Tables.Compact j.degree (raisePairs j B a) :=
  Tables.shrink_compact _ _

private theorem raise_image {G H : Type} [Group G] [Group H] (p : G →* H)
    (k : List G) (hk : listGroup k = p.ker) (a : Linked.Answer (G × G)) :
    values (a.map (fun y => Adjust.enlarge k (y.project (MonoidHom.fst G G)))) =
      p ⁻¹' ((p.comp (MonoidHom.fst _ _)) '' values a) := by
  cases a with
  | none =>
    change (∅ : Set G) = _ ⁻¹' (_ '' ∅)
    rw [Set.image_empty,Set.preimage_empty]
  | some y =>
    have he := Adjust.enlarge_exact p k hk (y.project (MonoidHom.fst _ _))
    rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,Set.image_image] at he
    exact he

theorem raisePairs_exact (a : PairedAnswer j) :
    values (raisePairs j B a) =
      B.pairMap ⁻¹' ((B.pairMap.comp (MonoidHom.fst _ _)) '' values a) :=
  (Tables.shrink_exact _ _).trans
    (raise_image B.pairMap B.gens (B.generated.trans B.pairMap_ker.symm) a)

theorem raisePairs_good (a : PairedAnswer j)
    (ha : values a = pairedSet B.pairMap j.left.solutions j.right.solutions) :
    (B.upperRequest hb).Good (raisePairs j B a) := by
  refine ⟨(raisePairs_exact j B a).trans ?_,raisePairs_short j B a⟩
  have he := congrArg (fun V => B.pairMap ⁻¹'
    ((B.pairMap.comp (MonoidHom.fst _ _)) '' V)) ha
  apply he.trans
  apply (congrArg (Set.preimage B.pairMap)
    (paired_projection B.pairMap j.left.solutions j.right.solutions)).trans
  exact (B.upper_target hb).symm

def upperReply := raisePairs j B (singleRead j hd z)

theorem valid_upper (hz : (j.single hd).Valid B z) :
    (B.upperRequest hb).Good (upperReply j hd z B) :=
  raisePairs_good j B hb _ (singleRead_exact j hd z B hz)

theorem upperReply_short : Tables.Compact j.degree (upperReply j hd z B) :=
  raisePairs_short _ _ _

end GI.Faithful.Ordinary.Frame
