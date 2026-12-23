import Curvature.Restart.NormalBounds.Prefix
import Curvature.Restart.NormalBounds.Restriction
import Curvature.Terminal.InitialEnd
import Curvature.WaveAtlas.Spatial.Translation

/-!
# The exterior chart of the initial coordinates

For Lemma `st:a20-reference-buffer:coefficients`. The chart system of the restart estimates for the
initial end with radius one has the identity as its first chart on `{|x| > 1}`. The bounds of the
arrays in this chart are therefore bounds of the partial derivatives of the Cartesian arrays on
`{|x| > 2}`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal.Entry

open ClassicalLapse (InitialCharts)
open Extension.Classical (MemW Wnorm)
open Harmonic (X metricMatrix)
open Mixed (derivs)
open Restart.NormalBounds (ChartBound)
open Restart.NormalBounds.Dilation (entriesIso)
open Sobolev (axis classicalGradient)
open Strategy.NormalGraph (SpaceData)
open Weighted (JetIndex derivative exterior vol)

local notation "S₃" => 𝓘(ℝ,X)

section Partials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The partial derivatives of a smooth field which on `{|x| > 2}` is the image of u under an
isometry of the array types. -/
theorem partial_exterior (e : E ≃ₗᵢ[ℝ] F) {u : X → E} {v : X → F} {q : ℕ} (hv : ContDiff ℝ ∞ v)
    (he : ∀ y, 2 < ‖y‖ → v y = e (u y)) (hu : MemW (exterior 2) q 2 u) (α : JetIndex q) :
    eLpNorm (derivs axis α.val v) 2 (volume.restrict {x : X | 2 < ‖x‖}) ≤
      Wnorm (exterior 2) q 2 u := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  have hl := Restart.NormalBounds.local_of_mem hu
  have h₁ : e ∘ u =ᵐ[vol (exterior 2)] v := by
    filter_upwards [ae_restrict_mem (exterior 2).isOpen.measurableSet] with y hy
    exact (he y hy).symm
  have h₂ := (hl.linear e.toContinuousLinearEquiv.toContinuousLinearMap).derivative_congr h₁ α
  have h₃ := WaveAtlas.Spatial.derivative_formula (V := exterior 2) hv.contDiffOn α.val
  rw [Mixed.derivs_axis]
  refine (eLpNorm_congr_ae (h₂.trans h₃).symm).trans_le ?_
  exact (InitialEnd.partial_norm_le e hl le_rfl α).trans
    (Finset.single_le_sum (f := fun α : JetIndex q =>
      eLpNorm (derivative (exterior 2) α.val u) 2 (vol (exterior 2))) (fun _ _ => zero_le)
        (Finset.mem_univ α))

omit [FiniteDimensional ℝ E] in
theorem gradient_contDiff {f : X → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (classicalGradient f) :=
  (contDiff_piLp 2).mpr fun _ => (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
/-- The gradient on `{|x| > 1}` only depends on the values there. -/
theorem gradient_exterior {f g : X → E} (he : ∀ y, 1 < ‖y‖ → f y = g y) {y : X} (hy : 1 < ‖y‖) :
    classicalGradient f y = classicalGradient g y := by
  have h : f =ᶠ[𝓝 y] g := by
    filter_upwards [(exterior 1).isOpen.mem_nhds (show y ∈ exterior 1 from hy)] with z hz
    exact he z hz
  exact PiLp.ext fun i => congrArg (fun L : X →L[ℝ] E => L (axis i)) h.fderiv_eq

end Partials

/-- The coefficients in a chart which is the identity on `{|x| > 1}`. -/
theorem coefficients_identity {χ : OpenPartialHomeomorph X X}
    (h : ∀ y, 1 < ‖y‖ → χ.symm y = y) (k : BilinearField 𝓘(ℝ,X) X) {y : X} (hy : 1 < ‖y‖)
    (v w : X) : Curvature.Atlas.coefficients χ k y v w = k y v w := by
  have he : χ.symm =ᶠ[𝓝 y] id := by
    filter_upwards [(exterior 1).isOpen.mem_nhds (show y ∈ exterior 1 from hy)] with z hz
    exact h z hz
  have hd : mfderiv S₃ S₃ χ.symm y = ContinuousLinearMap.id ℝ X :=
    mfderiv_eq_fderiv.trans (he.fderiv_eq.trans fderiv_id)
  let K : X → X →L[ℝ] X →L[ℝ] ℝ := k
  have h₁ : ∀ (z : X) (L : X →L[ℝ] X), z = y → L = ContinuousLinearMap.id ℝ X →
      K z (L v) (L w) = K y v w := by
    rintro _ _ rfl rfl
    rfl
  exact h₁ (χ.symm y) (mfderiv S₃ S₃ χ.symm y) (h y hy) hd

section Charts

variable {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {S : SpaceData g₀ k₀} {Λ₀ : ℝ}
    {hb : CartesianBounds g₀ k₀ Λ₀} (A : InitialCharts (S.initialCoordinates hb).endData)

/-- The first chart of the system is the identity on `{|x| > 1}`. -/
theorem end_symm (y : X) (hy : 1 < ‖y‖) : (A.A.chart 0).symm y = y := by
  have hs : y ∈ (S.initialCoordinates hb).endData.Φ.source := ⟨trivial,hy⟩
  have he : A.A.chart 0 y = y := by
    refine (A.end_eq y hs).trans ?_
    change (1:ℝ)⁻¹ • y = y
    rw [inv_one,one_smul]
  have h := (A.A.chart 0).left_inv (A.end_source.symm ▸ hs)
  rwa [he] at h

theorem end_form (k : BilinearField 𝓘(ℝ,X) X) {y : X} (hy : 1 < ‖y‖) :
    entriesIso (A.A.form k 0 y) = components k y := by
  ext i j
  exact coefficients_identity (end_symm A) k hy (axis i) (axis j)

theorem end_scalar (f : X → ℝ) {y : X} (hy : 1 < ‖y‖) : A.A.scalar f 0 y = f y :=
  congrArg f (end_symm A y hy)

/-- The gradient of the Cartesian array is the image of the first-order array of the chart. -/
theorem end_first (g : BilinearField 𝓘(ℝ,X) X) {y : X} (hy : 1 < ‖y‖) :
    classicalGradient (components g) y =
      LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 3 => entriesIso) (A.A.first g 0 y) :=
  (gradient_exterior (fun _ h => (end_form A g h).symm) hy).trans
    (congrFun (InitialEnd.gradient_isometry entriesIso (A.A.form g 0)) y)

theorem end_df (n : X → ℝ) {y : X} (hy : 1 < ‖y‖) : classicalGradient n y = A.A.df n 0 y :=
  gradient_exterior (fun _ h => (end_scalar A n h).symm) hy

variable {g k : BilinearField 𝓘(ℝ,X) X} {n : X → ℝ} {U : ℕ → ℝ} (h : ChartBound A.A g k n U)

include h

/-- The bound of the first chart on the partial derivatives of `Dg`. -/
theorem exterior_first (hg : ContDiff ℝ ∞ (components g)) {q : ℕ} (α : JetIndex q) :
    eLpNorm (derivs axis α.val (classicalGradient (components g))) 2
      (volume.restrict {x : X | 2 < ‖x‖}) ≤ ENNReal.ofReal (U q) := by
  refine (partial_exterior (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 3 => entriesIso)
    (gradient_contDiff hg) (fun y hy => end_first A g (one_lt_two.trans hy)) (h.mem q 0).1 α).trans
      ?_
  exact (le_self_add.trans le_self_add).trans (h.size q 0)

/-- The bound of the first chart on the partial derivatives of k. -/
theorem exterior_second (hk : ContDiff ℝ ∞ (components k)) {q : ℕ} (α : JetIndex q) :
    eLpNorm (derivs axis α.val (components k)) 2 (volume.restrict {x : X | 2 < ‖x‖}) ≤
      ENNReal.ofReal (U q) := by
  refine (partial_exterior entriesIso hk (fun y hy => (end_form A k (one_lt_two.trans hy)).symm)
    (h.mem q 0).2.1 α).trans ?_
  exact (le_add_self.trans le_self_add).trans (h.size q 0)

/-- The bound of the first chart on the partial derivatives of `Dn`. -/
theorem exterior_lapse (hn : ContDiff ℝ ∞ n) {q : ℕ} (α : JetIndex q) :
    eLpNorm (derivs axis α.val (classicalGradient n)) 2 (volume.restrict {x : X | 2 < ‖x‖}) ≤
      ENNReal.ofReal (U q) := by
  refine (partial_exterior (LinearIsometryEquiv.refl ℝ (Sobolev.Gradient 3 ℝ))
    (gradient_contDiff hn) (fun y hy => end_df A n (one_lt_two.trans hy)) (h.mem q 0).2.2 α).trans
      ?_
  exact le_add_self.trans (h.size q 0)

end Charts

end Curvature.Terminal.Entry
