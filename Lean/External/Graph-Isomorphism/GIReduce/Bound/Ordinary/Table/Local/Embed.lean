module

public import GIReduce.Bound.Ordinary.Table.Local.Split

@[expose] public section

/-!
# Embedding correlated table coordinates

The two projected images need not be independent inside the original
group. We send each pair together, and recover a simultaneous lift by
sifting in the graph of the embedding. The inverse is required only
on the image.
-/

namespace GI.Faithful.Ordinary.Table.Local.Split

open GI.Tables

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G} (S : Split R)
    (Z : LocalBase d)

def embed : G × Z.group →* S.top.range × (S.auxiliary Z).group :=
  (S.top.rangeRestrict.comp (MonoidHom.fst _ _)).prod
    ((addAuxiliary S.tail Z).action.rangeRestrict.comp
      (S.localAction.rangeRestrict.prodMap (MonoidHom.id _)))

theorem injective : Function.Injective (S.embed Z) := by
  intro x y h
  have h₁ : S.top.rangeRestrict x.1 = S.top.rangeRestrict y.1 := congrArg Prod.fst h
  have h₂ : (addAuxiliary S.tail Z).action.rangeRestrict
      (S.localAction.rangeRestrict x.1, x.2) =
      (addAuxiliary S.tail Z).action.rangeRestrict
      (S.localAction.rangeRestrict y.1, y.2) := congrArg Prod.snd h
  have he := (addAuxiliary S.tail Z).injective (congrArg Subtype.val h₂)
  have hs := congrArg Prod.snd he
  have ht := congrArg Subtype.val (congrArg Prod.fst he)
  exact Prod.ext (S.joint (Prod.ext (congrArg Subtype.val h₁) ht)) hs

def back : S.top.range × (S.auxiliary Z).group → G × Z.group :=
  Lifts.preimage (addAuxiliary R Z).action (addAuxiliary S.head (S.auxiliary Z)).action
    (S.embed Z) (addAuxiliary R Z).gens

theorem inverse : Function.LeftInverse (S.back Z) (S.embed Z) := by
  intro x
  apply S.injective Z
  apply (Lifts.preimage_spec (addAuxiliary R Z).action
    (addAuxiliary S.head (S.auxiliary Z)).action (addAuxiliary R Z).injective
    (addAuxiliary S.head (S.auxiliary Z)).injective (S.embed Z)
    (addAuxiliary R Z).gens (S.embed Z x) _).2
  rw [(addAuxiliary R Z).generated]
  exact ⟨x, Subgroup.mem_top _, rfl⟩

variable (w : Tables.Question d G)

def send := Wreath.map (Fin w.problem.q) (S.embed w.extra)

abbrev rebase : Tables.Question d S.top.range where
  extra := S.auxiliary w.extra
  problem := ⟨w.problem.q, w.problem.positive, w.problem.short,
    w.problem.left.project (S.send w), w.problem.right.project (S.send w)⟩

def read (z : (S.rebase w).problem.Source) : w.problem.Source :=
  ⟨fun i => S.back w.extra (z.base i), z.outer⟩

theorem inverse_wreath : Function.LeftInverse (S.read w) (S.send w) := by
  intro z
  exact Wreath.ext (funext fun i => S.inverse w.extra (z.base i)) rfl

def request := Table.request S.head (S.rebase w)

theorem topLog : (S.request w).topLog = Nat.clog 2 (Nat.card S.top.range) :=
  Table.topLog S.head (S.rebase w)

theorem index : (S.request w).J.logIndex = Nat.clog 2 (Nat.card S.top.range) :=
  Table.index S.head (S.rebase w)

theorem degree : (S.request w).B.degree = S.t + w.extra.degree := rfl

theorem blocks : (S.request w).q = w.problem.q := rfl

end GI.Faithful.Ordinary.Table.Local.Split
