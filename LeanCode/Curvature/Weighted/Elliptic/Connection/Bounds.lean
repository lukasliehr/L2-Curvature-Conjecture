import Curvature.Weighted.Elliptic.Connection.Localize
import Curvature.Harmonic.InteriorHessian.Matrix
import Curvature.Weighted.Elliptic.Geometry

/-!
# Weighted height and Christoffel estimates for each end

In Lemma 16.21 (`st:fe016-1:connection`) the extension constant
comes from one fixed profile at unit scale. The matrix norm is
Frobenius for the ellipticity test and the same norm is used for
the Hilbert space estimates on its nine real entries.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Harmonic (metricMatrix)
open Harmonic.Buffered (symbols)
open Extension.Ball.Density (D₁)
open Far (Profile localization derivativeCost)

def profileCost (m : X → ℝ) :=
  (pointConstant (-1/2) + ENNReal.ofReal (3/2) * derivativeCost) * localization m

def connectionCost := profileCost χ

def insideCost (R r : ℝ) := profileCost (Far.narrow R r)

theorem profileCost_finite {m : X → ℝ} {a b : ℝ} (h : Profile m a b) :
    profileCost m < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨pointConstant_lt_top _,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top Far.derivativeCost_finite⟩) h.localization_finite

theorem connectionCost_finite : connectionCost < ⊤ := profileCost_finite Far.standard

theorem insideCost_finite {R r : ℝ} (hR : 1 ≤ R) (hr : R < r) (ht : r < 2*R) :
    insideCost R r < ⊤ := profileCost_finite (Far.adjustable hR hr ht)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne)

def excess (x : X) := metricMatrix (A.ends i) g x - 1

theorem excess_smooth : ContDiffOn ℝ ∞ (A.excess i) (exterior A.R₀) := by
  have h := Harmonic.smooth_metricMatrix hg (A.end_atlas i)
  rw [A.end_target] at h
  exact h.sub contDiffOn_const

theorem excess_bound : weightedNorm (exterior A.R₀) 2 (-1/2) (A.excess i) ≤ A.Qg :=
  Finset.single_le_sum (f := fun j => weightedNorm (exterior A.R₀) 2 (-1/2) (A.excess j))
    (fun _ _ => zero_le) (Finset.mem_univ _)

theorem excess_mem : MemWeighted (exterior A.R₀) 2 (-1/2) (A.excess i) :=
  ⟨classical_localSobolev ((A.excess_smooth i).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
    (A.excess_bound i).trans_lt A.Qg_finite⟩

theorem end_symbols_pointwise {x : X} (hx : x ∈ (A.ends i).target) :
    ‖symbols (metricMatrix (A.ends i) g) x‖ ≤ (3/2*A.Λ) * ‖D₁ (A.excess i) x‖ := by
  have hd := (Harmonic.smooth_metricMatrix hg (A.end_atlas i)).contDiffAt
    ((A.ends i).open_target.mem_nhds hx)
  have he : D₁ (A.excess i) x = D₁ (metricMatrix (A.ends i) g) x := by
    unfold excess D₁
    rw [fderiv_fun_sub (hd.differentiableAt (by simp)) (differentiableAt_const _)]
    simp
  rw [he]
  exact symbols_bound _ _ (zero_le_one.trans A.one) (A.inv_operator (.inl i) hx)

theorem end_profile {m : X → ℝ} {a b : ℝ} (hm : Profile m a b) :
    (⨆ x ∈ exterior (A.R₀*b), ‖powWeight (1/2) (A.excess i) x‖ₑ) +
      eLpNorm (powWeight (1/2) (symbols (metricMatrix (A.ends i) g))) 3
        (vol (exterior (A.R₀*b))) ≤ profileCost m * ENNReal.ofReal A.Λ * A.Qg := by
  letI := Harmonic.InteriorHessian.frobeniusInner 3
  obtain ⟨hh,hg⟩ := hm.exterior_bounds A.radius (A.excess_mem i) (A.excess_smooth i)
  have hΛ := zero_lt_one.trans_le A.one
  have hs : ∀ᵐ x ∂vol (exterior (A.R₀*b)),
      ‖powWeight (1/2) (symbols (metricMatrix (A.ends i) g)) x‖ ≤
        (3/2*A.Λ) * ‖powWeight (1/2) (D₁ (A.excess i)) x‖ := by
    filter_upwards [ae_restrict_mem (exterior (A.R₀*b)).isOpen.measurableSet] with x hx
    have ht := (A.end_mem i).mpr ((lt_mul_of_one_lt_right A.radius_pos
      (hm.inner.trans hm.order)).trans hx)
    rw [powWeight_norm,powWeight_norm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (A.end_symbols_pointwise i ht)
      (Real.rpow_pos_of_pos (weight_pos _) _).le
  have hn := mul_le_mul_right (A.excess_bound i) (localization m)
  have h₁ := (iSup₂_le hh).trans (mul_le_mul_right hn _)
  have h₂ := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hs 3).trans
    (mul_le_mul_right (hg.trans (mul_le_mul_right hn _)) _)
  refine (add_le_add (h₁.trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr A.one))) h₂).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/2),profileCost]
  ring

end Curvature.Weighted.Elliptic.AtlasData
