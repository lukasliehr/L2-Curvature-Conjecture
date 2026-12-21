import Curvature.Graph.AEAtlas.Basic

/-!
# Rescaled graph charts and the two-tensor arrays

The same affine derivative acts in each covariant slot of the metric
and second form. Comparison constants keep both powers of the scale.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.AEAtlas.Patch

open Harmonic (X metricMatrix)
open WaveAtlas (Layout array derivative)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r H Λ : ℝ} {N : ℕ} {E : Layout Y r H N} {e : OpenPartialHomeomorph Y X}
    (P : Patch E e) {x : X}

theorem coefficients (k : BilinearField S Y) (hx : x ∈ e.target) (u v : X) :
    Atlas.coefficients e k x u v =
      P.s^2 * Atlas.coefficients (E.θ P.i) k (P.φ x) u v := by
  obtain ⟨p,hp,rfl⟩ := e.surjOn hx
  rw [Atlas.coefficients_transition P.atlas hp (E.θ_atlas P.i) (P.inside hp),
    P.jacobian hx,P.affine p hp]
  simp only [smul_apply,ContinuousLinearMap.id_apply,map_smul,
    smul_eq_mul,φ,sq,mul_assoc]

theorem matrix (k : BilinearField S Y) (hx : x ∈ e.target) :
    metricMatrix e k x = P.s^2 • metricMatrix (E.θ P.i) k (P.φ x) := by
  ext i j
  rw [metricMatrix,metricMatrix,Matrix.smul_apply,Matrix.of_apply,Matrix.of_apply]
  exact P.coefficients k hx _ _

theorem values (k : BilinearField S Y) (hx : x ∈ e.target) :
    array e k x = P.s^2 • array (E.θ P.i) k (P.φ x) := by
  rw [array,array,P.matrix k hx]
  rfl

theorem gradients {g : BilinearField S Y} (hg : Atlas.SmoothEntries Initial.basis g)
    (hx : x ∈ e.target) :
    derivative e g x = P.s^3 • derivative (E.θ P.i) g (P.φ x) := by
  have he : array e g =ᶠ[𝓝 x] P.s^2 • (array (E.θ P.i) g ∘ P.φ) :=
    (e.open_target.eventually_mem hx).mono fun _ hy => P.values g hy
  have hd : HasFDerivAt P.φ (P.s • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul P.s).const_add P.c
  have hs := ((WaveAtlas.array_smooth (E.θ_atlas P.i) hg).contDiffAt
    ((E.θ P.i).open_target.mem_nhds (P.map hx))).differentiableAt (by simp)
  have hc := (hs.hasFDerivAt.comp x hd).const_smul (P.s^2)
  apply PiLp.ext
  intro i
  change fderiv ℝ (array e g) x (Sobolev.axis i) =
    P.s^3 • fderiv ℝ (array (E.θ P.i) g) (P.φ x) (Sobolev.axis i)
  rw [he.fderiv_eq,hc.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_smul,pow_succ P.s 2]

def ellipticity (Λ : ℝ) := max (P.s^2*Λ) (Λ/P.s^2)

theorem comparison [IsManifold S ∞ Y] {g : BilinearField S Y} (hc : E.Controlled g Λ)
    {A : ℝ} (ha : P.ellipticity Λ ≤ A) : Harmonic.Comparison g e A := by
  have hs := P.pos
  have hΛ := zero_lt_one.trans_le hc.lower
  have hup : P.s^2*Λ ≤ A := (le_max_left _ _).trans ha
  have hlo : Λ/P.s^2 ≤ A := (le_max_right _ _).trans ha
  have hi : A⁻¹ ≤ P.s^2 * Λ⁻¹ := by
    have hh := (inv_le_inv₀ ((by positivity : 0 < Λ/P.s^2).trans_le hlo)
      (by positivity : 0 < Λ/P.s^2)).mpr hlo
    rwa [inv_div,div_eq_mul_inv] at hh
  intro y hy v
  obtain ⟨hl,hu⟩ := hc.chart_comparison P.i _ (P.map hy) v
  rw [P.coefficients g hy]
  exact ⟨(mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans (by rw [mul_assoc]; gcongr),
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (by rw [← mul_assoc]; gcongr)⟩

end Curvature.Graph.AEAtlas.Patch
