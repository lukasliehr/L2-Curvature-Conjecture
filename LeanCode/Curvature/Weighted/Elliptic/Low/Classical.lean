import Curvature.Weighted.Elliptic.Low
import Curvature.Weighted.Elliptic.Euclidean

/-!
# First derivatives of Jacobi domain representatives

`st:a3-jacobi:weaker`. The two metric comparisons give a bound for
the differential of every transition on its entire domain. This
transfers the Euclidean derivative estimate directly to every chart.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace AtlasData
variable (A : AtlasData hg) {u : M → ℝ} {z : X → ℝ} {δ : ℝ}

theorem transition_bound (i q : A.Index) {x : X} (hx : x ∈ (A.chart i).target)
    (hp : (A.chart i).symm x ∈ (A.chart q).source) :
    ‖fderiv ℝ (A.chart q ∘ (A.chart i).symm) x‖ ≤ A.Λ := by
  obtain ⟨p,hi,rfl⟩ := (A.chart i).surjOn hx
  rw [(A.chart i).left_inv hi] at hp
  have hΛ := zero_lt_one.trans_le A.one
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ.le fun v => ?_
  have hb := ((A.comparison i).bound _ (mem_image_of_mem _ hi) v).2
  rw [Atlas.coefficients_transition (A.atlas i) hi (A.atlas q) hp] at hb
  have hl := ((A.comparison q).bound _ (mem_image_of_mem _ hp)
    (fderiv ℝ (A.chart q ∘ (A.chart i).symm) (A.chart i p) v)).1
  apply le_of_sq_le_sq _ (mul_nonneg hΛ.le (norm_nonneg _))
  rw [mul_pow,sq A.Λ,mul_assoc]
  exact (inv_mul_le_iff₀ hΛ).mp (hl.trans hb)

theorem pull_derivative (i q : A.Index) (hz : ContDiff ℝ 1 z)
    (he : z =ᵐ[volume] A.scalarPiece u q) {B : ℝ≥0∞}
    (hb : ∀ x, ‖fderiv ℝ z x‖ₑ ≤ B) {x : X} (hx : x ∈ (A.chart i).target) :
    ‖fderiv ℝ (A.pull q z ∘ (A.chart i).symm) x‖ₑ ≤ B * ENNReal.ofReal A.Λ := by
  let c := A.chart i
  let d := A.chart q
  by_cases hp : c.symm x ∈ d.source
  · have hh : A.pull q z ∘ c.symm =ᶠ[𝓝 x] z ∘ (d ∘ c.symm) := by
      filter_upwards [(c.continuousAt_symm hx).eventually (d.open_source.eventually_mem hp)]
        with y hy using indicator_of_mem hy _
    have ht : DifferentiableAt ℝ (d ∘ c.symm) x :=
      ((transition (A.atlas i) (A.atlas q)).contDiffAt
        ((c.symm.trans d).open_source.mem_nhds ⟨hx,hp⟩)).differentiableAt (by simp)
    rw [hh.fderiv_eq,fderiv_comp _ (hz.differentiable one_ne_zero _) ht,← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm]
    exact (mul_le_mul_left (hb _) _).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (A.transition_bound i q hx hp)) _)
  have hs : c.symm x ∉ tsupport (A.pull q z) := fun h =>
    hp (A.support_source q (A.pull_support q hz.continuous he h))
  have hh : A.pull q z ∘ c.symm =ᶠ[𝓝 x] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hs).comp_tendsto (c.continuousAt_symm hx)
  rw [hh.fderiv_eq,fderiv_const_apply,← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  exact zero_le

def cOneSize (v : M → ℝ) : ℝ≥0∞ :=
  (⨆ p, ‖v p‖ₑ) + ⨆ i, ⨆ x ∈ (A.chart i).target, ‖fderiv ℝ (v ∘ (A.chart i).symm) x‖ₑ

theorem derivative_sum {z : A.Index → X → ℝ} (hz : ∀ q, ContDiff ℝ 1 (z q))
    (he : ∀ q, z q =ᵐ[volume] A.scalarPiece u q)
    {B : ℝ≥0∞} (hb : ∀ q x, ‖fderiv ℝ (z q) x‖ₑ ≤ B)
    (i : A.Index) {x : X} (hx : x ∈ (A.chart i).target) :
    ‖fderiv ℝ (A.assemble z ∘ (A.chart i).symm) x‖ₑ ≤
      ∑ _q : A.Index, B * ENNReal.ofReal A.Λ := by
  let f (q : A.Index) := A.pull q (z q) ∘ (A.chart i).symm
  have hf (q : A.Index) : DifferentiableAt ℝ (f q) x :=
    (contMDiffAt_iff_contDiffAt.mp (((A.pull_smooth q (hz q) (he q)) _).comp x
      ((contMDiffAt_symm_of_mem_maximalAtlas (A.atlas i) hx).of_le
        (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))))).differentiableAt one_ne_zero
  change ‖fderiv ℝ (fun y => ∑ q, f q y) x‖ₑ ≤ _
  rw [fderiv_fun_sum (fun q _ => hf q)]
  exact (enorm_sum_le Finset.univ (fun q => fderiv ℝ (f q) x)).trans (Finset.sum_le_sum fun q _ =>
    A.pull_derivative i q (hz q) (he q) (hb q) hx)

end AtlasData

namespace CoreAtlas
variable (A : CoreAtlas M) {δ : ℝ}

theorem classical_pieces (hd : δ ∈ Ico (-1/2:ℝ) 0) : ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {u}, A.MemX δ u → ∃ z : A.Index → X → ℝ, (∀ q, ContDiff ℝ 1 (z q)) ∧
      (∀ q, z q =ᵐ[volume] A.scalarPiece u q) ∧
      ∀ q x, ‖fderiv ℝ (z q) x‖ₑ ≤ C * A.xNorm δ u := by
  obtain ⟨B,hB,h⟩ := euclidean_c1 hd
  refine ⟨B * pieceCost,ENNReal.mul_lt_top hB pieceCost_finite,fun {u} hu => ?_⟩
  have hm (q) : MemLp (hessian ⊤ (A.scalarPiece u q)) 4 volume := by
    have hh := (A.scalarPiece_local hu.1.1 q).hessian_local.aestronglyMeasurable
    rw [vol_top] at hh
    exact ⟨hh,ENNReal.sum_lt_top.mp hu.2 q (Finset.mem_univ _)⟩
  choose z hz he hb using fun q => h (A.piece_weighted hd.1 hu.1 q) (hm q)
  refine ⟨z,hz,he,fun q x => (hb q x).trans ?_⟩
  rw [mul_assoc,CoreAtlas.xNorm,mul_add pieceCost]
  refine mul_le_mul_right (add_le_add (A.piece_bound hd.1 hu.1.1 q) ?_) _
  refine le_trans ?_ (le_mul_of_one_le_left zero_le (le_self_add : 1 ≤ pieceCost))
  exact Finset.single_le_sum (f := fun j => eLpNorm (hessian ⊤ (A.scalarPiece u j)) 4 volume)
    (fun _ _ => zero_le) (Finset.mem_univ q)

end CoreAtlas
end Curvature.Weighted.Elliptic
