module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Costs
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Pointwise

@[expose] public section

/-!
# Enumerating the original batch elements in order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open EqualizerRAM

theorem internal_map {S : Type} [Group S] {n : ℕ} (u : S →* Perm n)
    (K : Subgroup S) (s : List S) (hs : listGroup s = K) :
    (internalGenerators K s hs).map (u.comp K.subtype) = s.map u := by
  rw [internalGenerators,List.map_pmap]
  exact List.pmap_eq_map (f := ⇑u) _

namespace Job

variable (x : Job) (j : x.I)

abbrev localGroup := x.N.A.batch (x.batch j)

abbrev localAct : x.localGroup j →* Perm x.a.width :=
  x.amb.comp (x.localGroup j).subtype

theorem local_faithful : Function.Injective (x.localAct j) :=
  (ambient_faithful x.N.R x.B.v).comp (x.localGroup j).subtype_injective

abbrev groupGenerators := x.N.A.batchGenerators x.N.R.domain x.N.R.positions x.N.R.ambient
  x.N.R.complete x.N.R.ambient_top (x.batch j)

abbrev elements := x.N.R.elements (x.batch j)

theorem internalized : (x.groupGenerators j).map (x.localAct j) =
    (x.supported (x.batch j)).map x.amb :=
  internal_map x.amb _ _ (x.N.A.supported_group x.N.R.domain x.N.R.positions x.N.R.ambient
    x.N.R.complete x.N.R.ambient_top _)

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

namespace Visible

variable (h : Visible Γ x)
include h

variable (j : ∀ i, (x i).I) (u : Shown Γ (fun i => board (x i).a)
    (fun i => (x i).batch (j i)))
include u

theorem groupGenerators :
    PermList Γ (fun i => ((x i).groupGenerators (j i)).map ((x i).localAct (j i))) :=
  Word.congr (h.supported _ u)
    (fun i => congrArg (Codec.permutation _).list.put ((x i).internalized (j i)).symm)

theorem elements (r : Rates Γ x) :
    PermList Γ (fun i => ((x i).elements (j i)).map ((x i).localAct (j i))) := by
  let : ∀ i, DecidableEq (x i).N.A.ambient := fun i => (x i).N.A.ambientEq
  obtain ⟨c,hc,hb⟩ := r.reserve
  have size (i : α) : Nat.card ((x i).localGroup (j i)) ≤ c i :=
    ((x i).prices (h.display.good i) (j i)).1.trans (hb i)
  let l := fun i => GI.Position.Batches.Mixed.enumerate ((x i).groupGenerators (j i)) (c i)
  have eq (i : α) : (x i).elements (j i) = l i := (x i).N.R.elements_eq _ (size i)
  apply Word.congr (f := fun i => (Codec.permutation _).list.put ((l i).map ((x i).localAct (j i))))
    _ (fun i => congrArg (Codec.permutation _).list.put
      (congrArg (List.map ((x i).localAct (j i))) (eq i).symm))
  apply GI.RAM.First.Affine.Chart.Seed.stages
    (fun i => GI.Position.Batches.regular ((x i).localGroup (j i))) (fun _ => 1)
    (fun i => (x i).localAct (j i)) (fun i => (x i).groupGenerators (j i))
    h.total hc (h.groupGenerators j u)
    (fun i => (GI.Position.Batches.Mixed.enumerate_length _ _).trans (size i))
  intro β Δ e k he g z hg hz
  have hn := h.total.pull (Δ := Δ) e k he
  apply (bit_isZero (hg.distance_num hz hn)).congr
  intro i
  change _ = bit (1 * g i = 1 * z i)
  rw [one_mul,one_mul,Scan.distance_eq,((x (e i)).local_faithful (j (e i))).eq_iff]

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

