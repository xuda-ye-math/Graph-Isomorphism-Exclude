module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Lists
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Diagonal
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame

@[expose] public section

/-!
# The numbered chart with one owner per pair of old slots

The two copies have the same row index. The roots of the new top
use the old top kernel in the first component and the center preimage
as the independent part of the second component.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful Centers Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)

def fst : carrier q Z →* H := (MonoidHom.fst H H).comp (read q Z)
def snd : carrier q Z →* H := (MonoidHom.snd H H).comp (read q Z)

def denote : carrier q Z →* pairs (MonoidHom.id G) Z :=
  (Centers.image q Z).comp (number q Z).symm.toMonoidHom

theorem denote_onto (hq : Function.Surjective q) : Function.Surjective (denote q Z) :=
  (image_onto q Z hq).comp (number q Z).symm.surjective

theorem denote_val (x : carrier q Z) :
    (denote q Z x).val = (q (fst q Z x),q (snd q Z x)) := rfl

theorem denote_ker : (denote q Z).ker = (q.ker.prod q.ker).comap (read q Z) := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    have he := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  exact fun hx => MonoidHom.mem_ker.mpr (Subtype.ext (Prod.ext hx.1 hx.2))

def clip (b : I → Bool) (x : carrier q Z) :=
  enter q Z C W hw (C.clip b (fst q Z x),C.clip b (snd q Z x))

def chart : Cover.Chart (carrier q Z) Q I (n+n) where
  view := view q Z
  top := C.top.comp (fst q Z)
  roots := generators q Z C W hw C.roots
  generated := by rw [generators_eq,C.generated,MonoidHom.comap_ker]; rfl
  invisible := invisible q Z C W hw
  clip := clip q Z C W hw
  rows := C.rows
  complete := C.complete

theorem chart_action : (chart q Z C W hw).view.ρ.toPerm = (carrier q Z).subtype :=
  view_action q Z

theorem chart_top (π : G →* Q) (h : C.top = π.comp q) :
    (chart q Z C W hw).top = (top π Z).comp (denote q Z) :=
  MonoidHom.ext fun x => DFunLike.congr_fun h (fst q Z x)

theorem same_top (π : G →* Q) (h : C.top = π.comp q) (hz : Z ≤ π.ker)
    (x : H × H) (hx : x ∈ pairs q Z) : C.top x.1 = C.top x.2 := by
  have hu := MonoidHom.mem_ker.mp (hz ((mem_pairs q Z x).mp hx))
  rw [map_mul,map_inv,mul_inv_eq_one] at hu
  rw [h,MonoidHom.comp_apply,MonoidHom.comp_apply,hu]

theorem invisible_ker (hi : listGroup C.invisible = q.ker) :
    listGroup (chart q Z C W hw).invisible = (denote q Z).ker := by
  rw [denote_ker]
  exact invisible_eq q Z C W hw hi

theorem relations_comap (E : Subgroup G) (N : List H)
    (hi : listGroup C.invisible = q.ker) (hN : listGroup N = E.comap q) :
    listGroup (relations q Z C W hw N) =
      (diag (MonoidHom.id G) Z E).comap (denote q Z) := by
  rw [relations_eq q Z C W hw N hi,hN]
  ext x
  rw [mem_comap,mem_comap,mem_diag]
  constructor
  · exact fun hx => ⟨hx.2,hx.1.1⟩
  exact fun hx => ⟨⟨hx.2,mem_top _⟩,hx.1⟩

end GI.Abelian.Preliminary.Paired
