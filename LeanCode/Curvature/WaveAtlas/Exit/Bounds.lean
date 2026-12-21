import Curvature.WaveAtlas.Exit.Data

/-!
# Exit from the second coordinate chart

Use the full spatial comparison on the original end and cores.
Lift a centered line segment in the first chart. Its length
is too short to leave the second coordinate ball, by the
centered ball estimate obtained from the placed-patch exit lemma.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.WaveAtlas.Exit

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] {r R Λ : ℝ} {N : ℕ}
    {L : Layout Y r R N} {i j : L.Patches} {x : Y}
    {g : BilinearField S Y} (hg : IsRiemannian S g) (hc : L.Controlled g Λ)

def shifted (χ : OpenPartialHomeomorph Y X) (p : Y) :=
  χ.transHomeomorph (Homeomorph.subRight (χ p))

omit [T2Space Y] in
theorem shifted_atlas {χ : OpenPartialHomeomorph Y X}
    (hχ : χ ∈ maximalAtlas S ∞ Y) (p : Y) :
    shifted χ p ∈ maximalAtlas S ∞ Y := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  have hh : ContMDiff S S ∞ (fun z => z + χ p) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  exact ⟨(contMDiffOn_of_mem_maximalAtlas hχ).sub_const _,
    (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp hh.contMDiffOn Subset.rfl⟩

omit [T2Space Y] [IsManifold S ∞ Y] in
theorem shifted_comparison {χ : OpenPartialHomeomorph Y X}
    (hχ : χ ∈ maximalAtlas S ∞ Y) (p : Y) (h : Harmonic.Comparison g χ Λ) :
    Harmonic.Comparison g (shifted χ p) Λ := by
  intro y hy v
  have hm : y+χ p ∈ χ.target := hy
  have hf : ⇑(shifted χ p).symm = χ.symm ∘ (fun z => z+χ p) := rfl
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ hm).mdifferentiableAt (by simp)
  have he : HasFDerivAt (fun z => z+χ p) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).add_const _
  unfold Curvature.Atlas.coefficients
  rw [hf,mfderiv_comp (f := fun z => z+χ p) y hd
    he.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,he.fderiv]
  exact h _ hm v

variable (hi : x ∈ L.U i) (hj : x ∈ L.U j)
include hc

omit [T2Space Y] [IsManifold S ∞ Y] in
theorem first_small {y : X} (hy : y ∈ ball (0:X) (2*(r/(16*Λ)))) : ‖y‖ < r/4 :=
  (mem_ball_zero_iff.mp hy).trans_le ((small_radius L.r_mem.1 hc.lower).trans
    (by linarith [L.r_mem.1]))

include hg hi in
omit [T2Space Y] in
theorem first_distance {y : X} (hy : y ∈ ball (0:X) (2*(r/(16*Λ)))) :
    hg.edist x ((L.θ i).symm (y+L.θ i x)) ≤ ENNReal.ofReal (√Λ * ‖y‖) := by
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L.θ i x + t • y ∈ (L.θ i).target := by
    refine inside hi ?_
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans (first_small hc hy).le
  have hd := Harmonic.lifted_segment hg (L.θ_atlas i) (zero_le_one.trans hc.lower)
    (fun z hz v => (hc.chart_comparison i z hz v).2) (L.θ i x) y hh
  rwa [(L.θ i).left_inv hi.1,add_comm] at hd

include hg hi hj in
theorem overlap {y : X} (hy : y ∈ ball (0:X) (2*(r/(16*Λ)))) :
    (L.θ i).symm (y+L.θ i x) ∈ (L.θ j).source ∧
      ‖L.θ j ((L.θ i).symm (y+L.θ i x)) - L.θ j x‖ < r/4 := by
  let c := shifted (L.θ j) x
  have hΛ := zero_lt_one.trans_le hc.lower
  have hΛ' := Real.sqrt_pos.mpr hΛ
  have hr := L.r_mem.1
  have hm : 0 < (√Λ)⁻¹ := by positivity
  have hM : (√Λ)⁻¹ ≤ √Λ :=
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hc.lower)).trans (Real.one_le_sqrt.mpr hc.lower)
  have ht : closedBall (0:X) (r/4) ⊆ c.target := by
    intro z hz
    change z + L.θ j x ∈ (L.θ j).target
    exact inside hj (by rw [add_sub_cancel_right]; exact mem_closedBall_zero_iff.mp hz)
  have hb (z) (hz : z ∈ ball (0:X) (r/4)) (v : X) :
      (√Λ)⁻¹ ^ 2 * ‖v‖^2 ≤ Curvature.Atlas.coefficients c g z v v ∧
        Curvature.Atlas.coefficients c g z v v ≤ √Λ ^ 2 * ‖v‖^2 := by
    rw [inv_pow,Real.sq_sqrt hΛ.le]
    exact shifted_comparison (L.θ_atlas j) x (hc.chart_comparison j) z
      (ht (ball_subset_closedBall hz)) v
  have he := hg.centered_ball_image (shifted_atlas (L.θ_atlas j) x) hj.1
    (show c x = 0 from sub_self _) (by positivity) ht hm hM hb
    (b := (√Λ)⁻¹ * (r/4)) (by positivity) le_rfl
  let q := (L.θ i).symm (y+L.θ i x)
  have hq : q ∈ hg.spatialBall x ((√Λ)⁻¹ * (r/4)) := by
    refine (first_distance hg hc hi hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
    rw [lt_inv_mul_iff₀ hΛ',← mul_assoc,Real.mul_self_sqrt hΛ.le]
    have hn := (lt_div_iff₀ (by positivity : 0 < 16*Λ)).mp
      (show ‖y‖/2 < r/(16*Λ) by linarith [mem_ball_zero_iff.mp hy])
    nlinarith
  have hle := mem_ball_zero_iff.mp (he.2.2 (mem_image_of_mem c hq))
  rw [mul_comm, mul_div_cancel_right₀ _ hm.ne'] at hle
  exact ⟨he.1 hq,hle⟩

end Curvature.WaveAtlas.Exit
