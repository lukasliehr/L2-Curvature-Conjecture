import Curvature.Restart.NormalBounds.Ordered
import Curvature.Hilbert.NFAtlas.Partial
import Curvature.Calculus.MatrixBounds
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# The finite cover in the given normal labels

Restrict each chart once to its smaller target. On the resulting
full targets the same coordinates work for every time, member and
spatial order, including order zero.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Matrix
open Harmonic (X metricMatrix volumeMeasure)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ} (A : Atlas M N)

def smaller (i : Fin (N+1)) :=
  ((A.chart i).symm.restrOpen (Ω i) (Ω i).isOpen).symm

theorem smaller_atlas (i : Fin (N+1)) : smaller A i ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas (A.atlas i)).mono (fun _ hx => hx.1),
    (contMDiffOn_symm_of_mem_maximalAtlas (A.atlas i)).mono (fun _ hx => hx.1)⟩

theorem smaller_target (i : Fin (N+1)) : (smaller A i).target = (Ω i : Set X) :=
  inter_eq_right.mpr (A.subset i)

theorem finite_cover (x : M) : ∃ i, x ∈ (smaller A i).source := A.cover x

theorem smaller_comparison {g : BilinearField I M} {L : ℝ} {i : Fin (N+1)}
    (h : Green.Comparison g (A.chart i) (A.chart i).source L) :
    Green.Comparison g (smaller A i) (smaller A i).source L :=
  ⟨Subset.rfl,h.one,fun _ hy v => h.bound _
    ((A.chart i).image_source_eq_target.ge ((A.subset i)
      ((smaller_target A i).le ((smaller A i).image_source_eq_target.le hy)))) v⟩

def spatialCost (L : ℝ) (U : ℕ → ℝ) (m : ℕ) :=
  3 ^ ((m:ℝ)/2) * (3 * L + arrayConstant * U (m+2))

namespace ChartBound

variable {A} {g k : BilinearField I M} {n : M → ℝ} {U : ℕ → ℝ}
    (h : ChartBound A g k n U)
    (hg : IsRiemannian I g) {L : ℝ} {i : Fin (N+1)}
    (hL : Green.Comparison g (A.chart i) (A.chart i).source L) {x : X}

include hg hL in
theorem metric_value (hx : x ∈ Ω i) : ‖A.form g i x‖ ≤ 3 * L := by
  have hs := (Harmonic.metricMatrix_two hg (A.atlas i)).symm x (A.subset i hx)
  have he (v : X) : L⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ metricMatrix (A.chart i) g x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ metricMatrix (A.chart i) g x *ᵥ v.ofLp ≤ L * ‖v‖^2 := by
    rw [Harmonic.metric_quadratic]
    exact hL.bound _ ((A.chart i).image_source_eq_target.ge (A.subset i hx)) v
  have hb := (MatrixBounds.elliptic hs (inv_pos.mpr hL.positive)
    ((inv_le_one_of_one_le₀ hL.one).trans hL.one) he).1
  have hh : ‖A.form g i x‖ = ‖metricMatrix (A.chart i) g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Extension.Classical.matrix_length_sq,frobenius_norm_sq]
    rfl
  rw [hh]
  push_cast at hb
  have hh' : √3 ≤ (3:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact hb.trans (mul_le_mul_of_nonneg_right hh' hL.positive.le)

include h hg hL in
theorem metric_order (m : ℕ) (hx : x ∈ Ω i) :
    ‖D m (A.form g i) x‖ ≤ spatialCost L U m := by
  let C := 3 * L + arrayConstant * U (m+2)
  have hl := hL.positive
  have hc := zero_le_one.trans ClassicalLapse.one_le_arrayConstant
  have hu := h.nonneg (m+2)
  have hh : 0 ≤ C := by unfold C; positivity
  have hs := (h.smooth i).1
  have hp (σ : Weighted.StringIndex m) : ‖D m (A.form g i) x σ‖ ≤ C := by
    let α := Weighted.multiplicity σ
    have hα : Weighted.degree α = m := Weighted.degree_multiplicity σ
    have he := Sobolev.directional_perm (Ω i).isOpen (hs.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
      (show (Weighted.directions σ).length ≤ m by simp [Weighted.directions])
      (Weighted.directions_perm σ) hx
    change ‖Sobolev.directional (Weighted.directions σ) (A.form g i) x‖ ≤ C
    rw [he]
    change ‖classicalPartial α (A.form g i) x‖ ≤ C
    by_cases hz : α = 0
    · rw [hz,ClassicalLapse.NFAtlas.partial_zero]
      exact (metric_value hg hL hx).trans (le_add_of_nonneg_right (mul_nonneg hc hu))
    obtain ⟨β,j,hβ⟩ := ClassicalLapse.NFAtlas.split_index hz
    rw [hβ,Weighted.degree_step] at hα
    rw [hβ,← ClassicalLapse.NFAtlas.inner_part (Ω i).isOpen hs β j hx]
    let P : Sobolev.Gradient 3 MatArray →L[ℝ] MatArray := PiLp.proj 2 _ j
    have hd := ClassicalLapse.NFAtlas.partial_post (Ω i).isOpen (h.first_smooth i) P β hx
    refine (congrArg norm hd).trans_le ?_
    have hi := ClassicalLapse.smooth_arrays i (h.first_smooth i) (h.mem (m+2) i).1
      (show Weighted.degree β ≤ m by omega) hx
    have hz : Wnorm (Ω i) (m+2) 2 (A.first g i) ≤ ENNReal.ofReal (U (m+2)) :=
      le_self_add.trans (le_self_add.trans (h.size _ _))
    exact (PiLp.norm_apply_le _ j).trans (hi.trans ((mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hu hz) hc).trans (le_add_of_nonneg_left (by positivity))))
  change _ ≤ 3 ^ ((m:ℝ)/2) * C
  apply le_of_sq_le_sq _ (by positivity)
  rw [D_sq,mul_pow,Real.rpow_div_two_eq_sqrt _ (by norm_num),Real.rpow_natCast,
    pow_right_comm,Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum fun σ _ => pow_le_pow_left₀ (norm_nonneg _) (hp σ) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Weighted.StringIndex m) = 3^m by simp [Weighted.StringIndex]]
  push_cast
  rfl

include h in
theorem second_order (m : ℕ) (hx : x ∈ Ω i) :
    ‖D m (A.form k i) x‖ ≤ 3^((m:ℝ)/2) * arrayConstant * U (m+2) :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (h.pointwise m i x hx))

end ChartBound
end Curvature.Restart.NormalBounds
