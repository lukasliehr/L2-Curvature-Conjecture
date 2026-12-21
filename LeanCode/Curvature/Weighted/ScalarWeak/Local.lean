import Curvature.Weighted.Locality
import Curvature.Weighted.Products.Localize
import Curvature.Weighted.GeometricOps

/-!
# Local boundedness in the weak scalar equation

Lemma 16.10 (`st:fm016-2:scalar-weak`). A cutoff equal to one on a
neighbourhood of a compact set gives a global continuous representative
of the localized function. The coefficient V only needs local L².
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted

open Sobolev (HasWeakDeriv axis)

variable {Ω : Region} {u V : X → ℝ} {K : Set X}

theorem LocalSobolev.bounded_two (hu : LocalSobolev Ω 2 u) (hk : K ⊆ Ω) (hc : IsCompact K) :
    MemLp u ⊤ (volume.restrict K) := by
  obtain ⟨η,hη,_,_,hs,⟨W,_,hs',he⟩,_⟩ := euclidean_cutoff hc Ω.isOpen hk
  let z := fun x => η x • u x
  have hz : z =ᵐ[volume.restrict ((Ω : Set X) \ tsupport η)] 0 :=
    (ae_restrict_mem (Ω.isOpen.measurableSet.diff (isClosed_tsupport η).measurableSet)).mono
      fun x hx => by simp [z,image_eq_zero_of_notMem_tsupport hx.2]
  have hl := (hu.mul_smooth hη.contDiffOn).extend_closed (isClosed_tsupport η) hs hz
  obtain ⟨f,⟨hf,hfe⟩,_⟩ := hl.exists_continuous_two
  refine (Geometric.bounded_on_compact (Ω := Ω) hf.continuousOn hk hc).ae_eq ?_
  filter_upwards [ae_restrict_of_ae hfe,ae_restrict_mem hc.measurableSet] with x hx hx'
  rw [hx,indicator_of_mem (hk hx'),he _ (hs' hx'),one_smul]

theorem LocalSobolev.potential_two (hu : LocalSobolev Ω 2 u) (hv : LocalL2 Ω V) :
    LocalL2 Ω (fun x => V x * u x) := by
  intro K hk hc
  exact (hu.bounded_two hk hc).mul' (hv _ hk hc)

namespace Geometric
open RicciCoordinates (Mat density flux part coord_regular)

def operator (Ω : Region) (g : X → Mat 3) (V u : X → ℝ) (x : X) :=
  -laplace Ω g u x + V x * u x

variable {g : X → Mat 3} (hg : Metric Ω g)

include hg

theorem Metric.operator_local (hv : LocalL2 Ω V) (hu : LocalSobolev Ω 2 u) :
    LocalL2 Ω (operator Ω g V u) :=
  fun K hk hc => (hg.laplace_local hu K hk hc).neg.add (hu.potential_two hv K hk hc)

theorem Metric.density_smooth : ContDiffOn ℝ ∞ (density g) Ω := by
  have hc : ContDiffOn ℝ ∞ (fun x => (g x).det) Ω := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun _ _ => contDiffOn_const.mul
      (contDiffOn_prod fun i _ => coord_regular hg.smooth _ _)
  exact hc.sqrt fun _ hx => (hg.positive _ hx).det_pos.ne'

theorem Metric.flux_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (flux g i j) Ω :=
  hg.density_smooth.mul (coord_regular
    (matrix_inverse Ω.isOpen (by simp) hg.smooth (fun _ hx => (hg.positive _ hx).det_pos.ne')).1 i j)

def row (Ω : Region) (g : X → Mat 3) (u : X → ℝ) (i : Fin 3) (x : X) :=
  ∑ j, flux g i j x * gradient Ω u x j

def rowD (Ω : Region) (g : X → Mat 3) (u : X → ℝ) (i : Fin 3) (x : X) :=
  ∑ j, (flux g i j x * hessian Ω u x i j + part i (flux g i j) x * gradient Ω u x j)

theorem Metric.row_weak (hu : LocalSobolev Ω 2 u) (i : Fin 3) :
    HasWeakDeriv volume Ω [axis i] (row Ω g u i) (rowD Ω g u i) := by
  refine HasWeakDeriv.finset_sum (u := fun j x => flux g i j x * gradient Ω u x j)
    (w := fun j x => flux g i j x * hessian Ω u x i j +
      part i (flux g i j) x * gradient Ω u x j) Finset.univ fun j _ => ?_
  have hd : HasWeakDeriv volume Ω [axis i] (fun x => gradient Ω u x j)
      (fun x => hessian Ω u x i j) := by
    have hh := hu.first_partial j (α := Mixed.unitIndex i) (by simp)
    rw [Sobolev.HasWeakPartial,coordinateDirections_unit] at hh
    exact hh
  exact hd.mul_cutoff (hg.flux_smooth i j)

theorem Metric.divergence_eq (u : X → ℝ) {x : X} (hx : x ∈ Ω) :
    ∑ i, rowD Ω g u i x = density g x * laplace Ω g u x := by
  simp only [rowD,Finset.sum_add_distrib]
  rw [hg.laplace_formula u hx,mul_sub,sub_eq_add_neg]
  congr 1
  · simp only [Finset.mul_sum,flux,mul_assoc]
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hg.one.divergence_flux hx,neg_mul,Finset.sum_neg_distrib,
      mul_assoc,← Finset.mul_sum]

end Geometric
end Curvature.Weighted
