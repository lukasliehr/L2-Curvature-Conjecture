import Curvature.Optical.Alignment.ComponentCap
import Curvature.Optical.Alignment.Connections

/-!
# Traces of the connection arrays on a single slice

Lemma `st:fd115-3:connections` for `S = 0`. The proof on one slice of positive length uses only the
slice itself. The norm `X_∞` is the sum of the Fourier blocks of the prescribed slice.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere)
open Optical.Massive.Arrays (bulkCost)
open Optical.NormalData (Sign)
open Optical.Planar.Bands (fixedRealFourier)
open Optical.ShortNull (LeafChart)
open Sharp (Cutoff)
open Sharp.Euclidean (realSize)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ η : ℝ} {ι : Type*} [Fintype ι]

/-- The bounds `X_∞(F) ≤ M` and `‖F‖_{L²(dy)} ≤ M` on a single slice. -/
def CapTraceBound (C : Cutoff) (F : R₂ → EuclideanSpace ℝ ι) (M : ℝ) : Prop :=
  ∃ hF : MemLp F 2 volume, fixedRealFourier C (hF.toLp F) ≤ ENNReal.ofReal M ∧
    eLpNorm F 2 volume ≤ ENNReal.ofReal M

namespace CapBackground
variable (B : CapBackground Λ)

theorem area_eq :
    B.area = B.riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) :=
  (CoordinateDensity.volume_eq (d := 3) B.riemannian).symm

theorem norm_eq (q : ℝ≥0∞) (U : ι → Space → ℝ) : B.norm q U = eLpNorm (listLength U) q
    (B.riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) :=
  congrArg (fun μ => eLpNorm (listLength U) q μ) B.area_eq

/-- The spatial connection arrays of a smooth metric and frame are smooth. -/
theorem spatialArray_smooth (I : Fin 3 × Fin 3 × Fin 3) : ContDiff ℝ ∞ (B.spatialArray I) := by
  have hm := CoordinateDensity.metric_on (d := 3) B.riemannian
  have hg : ContDiff ℝ ∞ (CoordinateDensity.form (d := 3) B.g) := contDiffOn_univ.mp hm.smooth
  have hΓ := contDiffOn_univ.mp hm.smooth_christoffel
  have h : B.spatialArray I = fun x => CoordinateDensity.form (d := 3) B.g x
      (fderiv ℝ (B.E I.2.2) x (B.E I.1 x) +
        Chart.christoffel (CoordinateDensity.form (d := 3) B.g) x (B.E I.1 x) (B.E I.2.2 x))
      (B.E I.2.1 x) := funext fun x => by
    rw [spatialArray,ScreenRules.frameArray_chart B.riemannian B.smooth_E]
    rfl
  rw [h]
  exact (hg.clm_apply (((((B.smooth_E _).fderiv_right (by simp)).clm_apply (B.smooth_E _))).add
    ((hΓ.clm_apply (B.smooth_E _)).clm_apply (B.smooth_E _)))).clm_apply (B.smooth_E _)

end CapBackground

namespace CapData
variable (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ)

theorem graph_level (q : Strategy.Provisional.FaceLabels) : D.v σ (D.graph σ θ q,θ) = q.1 := by
  have h := D.graph_symm σ θ (D.graph σ θ q)
  rw [Diffeomorph.symm_apply_apply] at h
  exact (congrArg Prod.fst h).symm

theorem optical_level (q : Strategy.Provisional.FaceLabels) :
    D.v σ (D.optical σ θ q,θ) = q.1 := by
  have h := D.optical_symm σ θ (D.optical σ θ q)
  rw [Diffeomorph.symm_apply_apply] at h
  exact ((NormalizedPhase.label_fst (D.round σ θ) q).symm.trans
    ((congrArg (fun z => (NormalizedPhase.label (D.round σ θ) z).fst) h).trans
      (congrArg WithLp.fst ((NormalizedPhase.label (D.round σ θ)).apply_symm_apply _)))).symm

/-- The leaf chart `Ξ(z,y) = Φ⁻¹(z,θ(y))` through the initial graph of level c. -/
def leafChart : LeafChart (𝓡 3) D.g (fun x => D.v σ (x,θ)) (K^5) :=
  sliceLeaf (D.graph σ θ) (D.optical σ θ) D.riemannian D.one (D.graph_level σ θ)
    (D.optical_level σ θ) (D.comparison σ θ) c fun y a => by
      have hb := (D.leaf σ θ c).P.bounds y a
      rw [D.leaf_metric] at hb
      exact hb

theorem leafChart_point (y : R₂) : (D.leafChart σ θ c).map (c,y) = D.graph σ θ (c,y) :=
  sliceLeaf_point _ _ _ _ _ _ _ c _ y

/-- The pull-back of a list of functions on the slice to the graph chart of the section. -/
def pull (U : ι → Space → ℝ) (y : R₂) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => U i (D.graph σ θ (c,y))

theorem spatial_list (j : Fin 3) :
    D.norm 2 (fun I : Fin 3 × Fin 3 => D.spatialArray (j,I)) +
      D.norm 2 (D.d fun I : Fin 3 × Fin 3 => D.spatialArray (j,I)) ≤ ENNReal.ofReal (2*K*η) := by
  refine le_trans (add_le_add (eLpNorm_mono_real fun x => ?_) (eLpNorm_mono_real fun x => ?_))
    D.spatial
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact listLength_comp (Prod.mk_right_injective j) D.spatialArray x
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact listLength_comp (e := fun I : Fin 3 × Fin 3 × Fin 3 => (I.1,(j,I.2)))
      (fun I J h => by simpa [Prod.ext_iff] using h) (D.d D.spatialArray) x

/-- **Lemma** `st:fd115-3:connections` for `S = 0`. -/
theorem connections (x₀ : Space) (C : Cutoff) :
    (∀ j : Fin 3, CapTraceBound C (D.pull σ θ c fun I : Fin 3 × Fin 3 => D.spatialArray (j,I))
      (connectionConstant K Λ * η)) ∧
    CapTraceBound C (D.pull σ θ c fun I x => D.ambient x₀ x * D.A₀ I x)
      (connectionConstant K Λ * η) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans D.one
  have hc := zero_le_one.trans (one_le_localCost D.one D.one_ratio)
  have ht₀ := traceCost_nonneg (Fin 3 × Fin 3) (K := K^5) (by positivity)
  have hb₀ : 0 ≤ bulkCost (1/2) :=
    zero_le_one.trans (Massive.Arrays.one_le_bulkCost (by norm_num))
  have hη := D.range.1
  have h₁ : ENNReal.ofReal (traceCost (Fin 3 × Fin 3) (K^5)) * (ENNReal.ofReal (localCost K Λ) *
      ENNReal.ofReal (2*K*η)) = ENNReal.ofReal (arrayConstant K Λ * η) := by
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul ht₀,arrayConstant]
    congr 1
    ring
  have h₂ : ENNReal.ofReal (traceCost (Fin 3 × Fin 3) (K^5)) * ENNReal.ofReal (2*K*η) ≤
      ENNReal.ofReal (arrayConstant K Λ * η) := by
    rw [← h₁]
    refine mul_le_mul_right (le_mul_of_one_le_left bot_le ?_) _
    exact ENNReal.one_le_ofReal.mpr (one_le_localCost D.one D.one_ratio)
  have h₃ : ENNReal.ofReal (bulkCost (1/2)) * ENNReal.ofReal (arrayConstant K Λ * η) =
      ENNReal.ofReal (connectionConstant K Λ * η) := by
    rw [← ENNReal.ofReal_mul hb₀,connectionConstant,mul_assoc]
  have h₄ : ENNReal.ofReal (arrayConstant K Λ * η) ≤
      ENNReal.ofReal (connectionConstant K Λ * η) :=
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (arrayConstant_le D.one D.one_ratio) hη)
  refine ⟨fun j => ?_,?_⟩
  · have key := frame_trace (D.leafChart σ θ c) D.ortho
      (fun I : Fin 3 × Fin 3 => D.spatialArray_smooth (j,I)) (D.norm_eq 2 _).symm.le
      (D.norm_eq 2 (D.d fun I : Fin 3 × Fin 3 => D.spatialArray (j,I))).symm.le
      ((D.spatial_list j).trans_lt ENNReal.ofReal_lt_top) c
    simp only [D.leafChart_point σ θ c] at key
    obtain ⟨hF,h,h'⟩ := key
    have hs := (mul_le_mul_right (D.spatial_list j) _).trans h₂
    exact ⟨hF,h₃ ▸ Bootstrap.Blocks.fixed C (h.trans hs),h'.trans (hs.trans h₄)⟩
  · have hd := ((D.initial_face σ θ c).2.2.2 x₀).2
    obtain ⟨hg,hv⟩ := hd.volume 0 (left_mem_Icc.mpr le_rfl)
    have hb := (local_bound D.one D.one_ratio (D.norm 4 D.A₀) (D.norm 2 (D.d D.A₀))).trans
      (mul_le_mul_right D.temporal _)
    have key := cut_trace (D.leafChart σ θ c) D.ortho D.smooth_A₀ hd.smooth hd.range
      (hd.gradient 0 (left_mem_Icc.mpr le_rfl)) hv (D.norm_eq 4 D.A₀).symm.le
      (D.norm_eq 2 (D.d D.A₀)).symm.le
      (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) c
    simp only [D.leafChart_point σ θ c] at key
    obtain ⟨hF,h,h'⟩ := key
    have hs := (mul_le_mul_right hb _).trans h₁.le
    exact ⟨hF,h₃ ▸ Bootstrap.Blocks.fixed C (h.trans hs),h'.trans (hs.trans h₄)⟩

end CapData
end Curvature.Optical.Alignment
