import Curvature.Optical.Massive.Lists.Sums
import Curvature.Optical.Massive.Lists.Scalar
import Curvature.Sharp.MixedL4.Commute
import Curvature.Sharp.Euclidean

/-!
# Splitting the real and imaginary entries of a Fourier list

Each input index gives two real entries in the included list. The
extended identity is valid without an assumption of membership in
the order being tested. The commutation holds for every block.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive.Split
open Sharp (X Cutoff hSize coordinateLp coordinateLp_apply project realProject)
open Sharp.Euclidean (realSize component list_component)
open Sobolev (L2Class Hs)

variable {ι : Type*} [Fintype ι]
abbrev Source (ι : Type*) := EuclideanSpace ℂ ι
abbrev Target (ι : Type*) := EuclideanSpace ℝ (ι × Fin 2)

def piece (c : Fin 2) := if c = 0 then Complex.reCLM else Complex.imCLM

def splitPoint (ι : Type*) [Fintype ι] : Source ι →L[ℝ] Target ι :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun i => piece i.2 (x i.1)
    map_add' x y := PiLp.ext fun i => map_add (piece i.2) (x i.1) (y i.1)
    map_smul' c x := PiLp.ext fun i => map_smul (piece i.2) c (x i.1) }

def split (u : L2Class 2 (Source ι)) : L2Class 2 (Target ι) :=
  (splitPoint ι).compLpL 2 volume u

theorem split_ae (u : L2Class 2 (Source ι)) :
    ⇑(split u) =ᵐ[volume] fun x => WithLp.toLp 2 fun i => piece i.2 (u x i.1) :=
  (splitPoint ι).coeFn_compLpL u

def entry (u : L2Class 2 (Source ι)) (i : ι) := coordinateLp (EuclideanSpace.basisFun ι ℂ) i u

def realEntry (v : L2Class 2 (Target ι)) (i : ι) (c : Fin 2) :=
  component (EuclideanSpace.basisFun (ι × Fin 2) ℝ) (i,c) v

theorem entry_ae (u : L2Class 2 (Source ι)) (i : ι) : ⇑(entry u i) =ᵐ[volume] fun x => u x i := by
  simpa only [entry,EuclideanSpace.basisFun_repr] using!
    coordinateLp_apply (EuclideanSpace.basisFun ι ℂ) i u

theorem parts (u : L2Class 2 (Source ι)) (i : ι) :
    entry u i = realEntry (split u) i 0 + Complex.I • realEntry (split u) i 1 ∧
    star (entry u i) = realEntry (split u) i 0 - Complex.I • realEntry (split u) i 1 := by
  let a := realEntry (split u) i 0
  let b := realEntry (split u) i 1
  have ha : ⇑a =ᵐ[volume] fun x => (split u x (i,0) : ℂ) := list_component _ _
  have hb : ⇑b =ᵐ[volume] fun x => (split u x (i,1) : ℂ) := list_component _ _
  have h (z : ℂ) : z = (z.re:ℂ) + Complex.I * z.im := by rw [mul_comm,Complex.re_add_im]
  have h' (z : ℂ) : star z = (z.re:ℂ) - Complex.I * z.im := by
    simpa [sub_eq_add_neg] using h (conj z)
  constructor
  · apply Lp.ext
    filter_upwards [entry_ae u i,Lp.coeFn_add a (Complex.I • b),Lp.coeFn_smul Complex.I b,
      ha,hb,split_ae u] with x he hp hi h₁ h₂ hs
    change entry u i x = (a + Complex.I • b : Scalar) x
    rw [he,hp,Pi.add_apply,hi,Pi.smul_apply,h₁,h₂,hs]
    exact h _
  · apply Lp.ext
    filter_upwards [entry_ae u i,Lp.coeFn_star (entry u i),Lp.coeFn_sub a (Complex.I • b),
      Lp.coeFn_smul Complex.I b,ha,hb,split_ae u] with x he hc hp hi h₁ h₂ hs
    change (star (entry u i) : Scalar) x = (a - Complex.I • b : Scalar) x
    rw [hc,Pi.star_apply,he,hp,Pi.sub_apply,hi,Pi.smul_apply,h₁,h₂,hs]
    exact h' _

theorem size (s : ℝ) (u : L2Class 2 (Source ι)) :
    realSize s (split u) = hSize s (𝓕 u : L2Class 2 (Source ι)) := by
  apply ENNReal.rpow_left_injective (show (2:ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [ENNReal.rpow_two,ENNReal.rpow_two,Sharp.Euclidean.realSize_sq
    (EuclideanSpace.basisFun (ι × Fin 2) ℝ),Fintype.sum_prod_type,
    Sharp.hSize_sq (EuclideanSpace.basisFun ι ℂ) s _ (Lp.aestronglyMeasurable _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  have he : (𝓕 (entry u i) : Scalar) =ᵐ[volume] fun ξ => (EuclideanSpace.basisFun ι ℂ).repr
      ((𝓕 u : L2Class 2 (Source ι)) ξ) i := by
    rw [entry,Sharp.coordinate_fourier]
    exact coordinateLp_apply _ _ _
  rw [← Sharp.hSize_congr s he]
  exact (split_sq s (parts u i).1 (parts u i).2).symm

theorem domain {s : ℝ} (hs : 0 ≤ s) (u : L2Class 2 (Source ι)) :
    split u ∈ Set.range (Hs.realPhysical hs) ↔ u ∈ Set.range (Hs.physical hs) := by
  rw [Sharp.Interpolation.mem_real_iff,Hs.mem_range_physical_iff,Hs.mem_range_physical_iff]
  have h := size s u
  exact ⟨fun hm => ⟨Sobolev.weighted_measurable s (Lp.memLp _).1,h.symm.trans_lt hm.2⟩,
    fun hm => ⟨Sobolev.weighted_measurable s (Lp.memLp _).1,h.trans_lt hm.2⟩⟩

theorem project_split (C : Cutoff) (j : ℕ) (u : L2Class 2 (Source ι)) :
    split (project C j u) = realProject C j (split u) := by
  have he (i : ι) : entry (project C j u) i = project C j (entry u i) :=
    Sharp.coordinate_project _ _ _ _ _
  have hc (i : ι) (c : Fin 2) : realEntry (split (project C j u)) i c =
      realEntry (realProject C j (split u)) i c := by
    have hh := parts (project C j u) i
    rw [he] at hh
    have ha := project_parts C j (parts u i).1 (parts u i).2 hh.1 hh.2
    unfold realEntry
    rw [Sharp.MixedL4.component_project]
    fin_cases c
    · exact ha.1
    · exact ha.2
  have ha (ic : ι × Fin 2) : ∀ᵐ x ∂volume,
      split (project C j u) x ic = realProject C j (split u) x ic := by
    have he := list_component (split (project C j u)) ic
    change ⇑(realEntry (split (project C j u)) ic.1 ic.2) =ᵐ[volume] _ at he
    rw [hc] at he
    exact (he.symm.trans (list_component _ _)).mono fun _ hh => Complex.ofReal_injective hh
  exact Lp.ext ((ae_all_iff.mpr ha).mono fun _ hh => PiLp.ext hh)

end Curvature.Optical.Massive.Split
