module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Read
public import GIReduce.Abelian.Types.Masking

@[expose] public section

/-!
# The mask columns are computed from the chart roots

The root table has one block of a fixed length for each row.
Masking duplicates the row decision across this entire block. An
excluded root is replaced by the identity only in the first column.
This reconstructs the paired sift even when the chart has a kernel.
-/

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.Abelian.Types.Masking

variable {I G H : Type} [Group G] [Group H]

def flags (l : List I) (k : ℕ) (b : I → Bool) :=
  l.flatMap fun i => List.replicate k (b i)

theorem flags_length (l : List I) (k : ℕ) (b : I → Bool) :
    (flags l k b).length = l.length * k := by
  simp only [flags,List.length_flatMap,List.length_replicate,List.map_const',
    List.sum_replicate,smul_eq_mul]

def masked (u : List Bool) (r : List H) :=
  List.zipWith (fun b x => (if b then x else 1,x)) u r

theorem masked_right (u : List Bool) (r : List H) (h : u.length = r.length) :
    (masked u r).map Prod.snd = r := by
  apply List.ext_getElem
  · simp [masked,h]
  intro i hi hk
  simp only [List.getElem_map,masked,List.getElem_zipWith]

variable [DecidableEq I] (l : List I) (s : List G) (place : (I → G) →* H) (b : I → Bool)

theorem mask_unit (i : I) (x : G) :
    mask b (MonoidHom.mulSingle (fun _ => G) i x) =
      if b i then MonoidHom.mulSingle (fun _ => G) i x else 1 := by
  ext j
  change (if b j then (Pi.mulSingle i x : I → G) j else 1) =
    (if b i then (Pi.mulSingle i x : I → G) else 1) j
  by_cases h : j = i
  · subst j
    cases b i <;> rfl
  cases b i <;> simp [Pi.mulSingle_eq_of_ne h]

theorem mask_column (i : I) :
    (s.map (MonoidHom.mulSingle (fun _ => G) i)).map ((place.comp (mask b)).prod place) =
    masked (List.replicate s.length (b i))
      ((s.map (MonoidHom.mulSingle (fun _ => G) i)).map place) := by
  apply List.ext_getElem
  · simp [masked]
  intro k hk hl
  simp only [List.getElem_map,List.getElem_map,masked,List.getElem_zipWith,List.getElem_replicate,
    List.getElem_map,List.getElem_map,MonoidHom.prod_apply,MonoidHom.comp_apply,mask_unit]
  split <;> simp only [map_one]

theorem mask_pairs :
    pairs place l s b = masked (flags l s.length b) ((units l s).map place) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [pairs,units,flags,List.flatMap_cons,List.map_append,masked] at ih ⊢
    rw [List.zipWith_append (by simp),← ih]
    exact congrArg (fun z => z ++ _) (mask_column s place b i)

namespace Query

variable (q : Query)

def masks (b : q.I → Bool) :=
  masked (flags q.C.rows q.copies b) q.C.roots

structure MaskSpec : Prop where
  order : q.C.view.points = List.finRange q.n
  roots : q.C.roots.length = q.C.rows.length * q.copies
  clip : ∀ b x, q.C.clip b x = GI.Paired.lift q.C.view.ρ q.C.view.ρ
    q.C.view.points q.C.view.points (q.masks b) x

end Query
end GI.Quartic.Large.Linear.Jobs.ChartRAM

