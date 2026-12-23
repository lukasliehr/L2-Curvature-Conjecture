import Curvature.Optical.Lapse.FixedExterior.Amplitude
import Curvature.Optical.Lapse.FixedExterior.Sections

/-!
# The components of the exterior operator on one slice

Input for `st:lapse:fixed-exterior:bound`. On the slice at time `t` the phase is
`t|ξ| + x·ξ + |ξ|ρ = |ξ|u`, and the component of the operator along a frame multi-index is the
integral of the spatial-derivative estimate with the amplitude `q □u β^m w`, where `w` is `1`, `0`
or a component of `N`. The Riemannian density is at most `(6K³)^{1/2}` for a metric matrix with
entries bounded by `K`.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev Mixed
open AngularGeometry
open AngularGeometry.NormalSlab hiding region volume
open SlabCalculus hiding first
open Angular (Space Sphere)
open Buffer (coefMatrix)
open Chart (Form)
open Dispersive (angularD)
open Initial.Coercivity (radial)
open Initial.Differentiate (unit)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {J : Time.Domain}

/-- The bounds on the exterior fields, uniform in the time, the angle and the shell `R = 2^j`. The
matrix of the metric and the components of `N` in the frame `(e_i)` are bounded entrywise. -/
structure ExteriorBounds (D : NormalSlab J Space M) (χ : OpenPartialHomeomorph M Space)
    (u : ℝ × M × Sphere → ℝ) (K R₀ : ℝ) (E : ℤ → ℝ) : Prop where
  defect_le : ∀ t ∈ J.carrier, ∀ x ∈ outside R₀, ∀ θ,
    |opticalLapse D u (t,χ.symm x) θ - 1| ≤ ratio/2
  phase_le : ∀ t ∈ J.carrier, ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 5 → ∀ j : ℤ,
    ∀ x ∈ outside R₀, x ∈ shell j → ∀ θ, |derivs axis γ (fun y => remainder χ u (t,y) θ) x| ≤
      K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  angular_le : ∀ t ∈ J.carrier, ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 5 → ∀ j : ℤ,
    ∀ x ∈ outside R₀, x ∈ shell j → ∀ θ,
    ‖derivs axis γ (fun y => angularD (fun ν => remainder χ u (t,y) ν) θ) x‖ ≤
      K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  wave_le : ∀ t ∈ J.carrier, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ j : ℤ,
    ∀ x ∈ outside R₀, x ∈ shell j → ∀ θ,
    |derivs axis γ (fun y => box D (atAngle u θ) (t,χ.symm y)) x| ≤
      K * ((2:ℝ)^j)^(-(3/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  metric_le : ∀ t ∈ J.carrier, ∀ x ∈ outside R₀, ∀ i k,
    |coefMatrix (D.spatialIn χ (t,x)) i k| ≤ K
  defect_derivs : ∀ t ∈ J.carrier, ∀ γ : MultiIndex 3, 1 ≤ ∑ i, γ i → ∑ i, γ i ≤ 4 →
    ∀ x ∈ outside R₀, ∀ θ, |derivs axis γ (fun y => opticalLapse D u (t,χ.symm y) θ - 1) x| ≤ K
  normal_derivs : ∀ t ∈ J.carrier, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside R₀, ∀ θ i,
    |derivs axis γ (fun y => normalComponent D χ u i (t,χ.symm y) θ) x| ≤ K

variable {D : NormalSlab J Space M} {χ : OpenPartialHomeomorph M Space}
    {u : ℝ × M × Sphere → ℝ} {K R₀ R₁ B s₀ s₁ t : ℝ} {E : ℤ → ℝ} {q : M → ℂ} {h : Space → ℂ}
    {m r : ℕ}

theorem const_derivs {c : ℝ} (hc : |c| ≤ K) (γ : MultiIndex 3) (x : Space) :
    |derivs axis γ (fun _ : Space => c) x| ≤ K := by
  rw [derivs_word]
  by_cases h : (word γ).map axis = []
  · rw [h]
    exact hc
  · rw [words_const h]
    simpa using (abs_nonneg c).trans hc

/-- The determinant of a matrix with entries bounded by `K`. -/
theorem density_le (hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ M) (hK : 0 ≤ K) {z : ℝ × Space}
    (hz : z ∈ region J χ) (h : ∀ i k, |coefMatrix (D.spatialIn χ z) i k| ≤ K) :
    PhaseSlab.density D χ z ≤ √(6 * K^3) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 : PhaseSlab.density D χ z = √(coefMatrix (D.spatialIn χ z)).det := by
    rw [PhaseSlab.density,metricDensity_basis (stdOrthonormalBasis ℝ Space) b,
      metricDensity_of_positive b (D.spatialIn_symm hz hχ) (D.spatialIn_pos hz hχ)]
    congr 2
  rw [h1]
  refine Real.sqrt_le_sqrt ?_
  set A := coefMatrix (D.spatialIn χ z)
  have ht (i j k i' j' k' : Fin 3) : |A i j * A k i' * A j' k'| ≤ K^3 := by
    rw [abs_mul,abs_mul]
    calc |A i j| * |A k i'| * |A j' k'| ≤ K * K * K := by gcongr <;> exact h _ _
      _ = K^3 := by ring
  rw [Matrix.det_fin_three]
  have h2 := fun i j k i' j' k' => abs_le.mp (ht i j k i' j' k')
  linarith [(h2 0 0 1 1 2 2).2,(h2 0 0 1 2 2 1).1,(h2 0 1 1 0 2 2).1,(h2 0 1 1 2 2 0).2,
    (h2 0 2 1 0 2 1).2,(h2 0 2 1 1 2 0).1]

namespace ExteriorPhase
variable [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] (P : ExteriorPhase D χ u R₀)
include P

omit [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] in
theorem slice_maps (ht : t ∈ J.carrier) :
    MapsTo (fun x : Space => (t,x)) (outside R₀) (region J χ) :=
  fun _ hx => ⟨ht,P.range ▸ hx⟩

omit [T2Space M] in
theorem weight_joint (r : ℕ) (I : Fin r → Fin 4) : JointOn (region J χ)
    fun z : (ℝ × Space) × Sphere => weight D χ u r I (base χ z.1) z.2 := by
  have h (i : Fin 4) : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
      (Fin.cons 0 (fun i => normalComponent D χ u i (base χ z.1) z.2) : Fin 4 → ℝ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact jointOn_base (contDiffOn_const (c := (0:ℝ)))
    · exact P.component_joint j
  exact JointOn.prod fun k _ => h (I k)

omit [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] P in
/-- The weights `1`, `0` and `N_i` have derivatives through order four bounded by `K`. -/
theorem weight_derivs (b : ExteriorBounds D χ u K R₀ E) (hK : 1 ≤ K) (ht : t ∈ J.carrier)
    (hr : r ≤ 1) (I : Fin r → Fin 4) {γ : MultiIndex 3} (hγ : ∑ i, γ i ≤ 4) {x : Space}
    (hx : x ∈ outside R₀) (θ : Sphere) :
    |derivs axis γ (fun y => weight D χ u r I (t,χ.symm y) θ) x| ≤ K := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc (i : Fin 4) : |derivs axis γ (fun y =>
      (Fin.cons 0 (fun i => normalComponent D χ u i (t,χ.symm y) θ) : Fin 4 → ℝ) i) x| ≤ K := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact const_derivs (c := 0) (by simpa using hK₀) γ x
    · exact b.normal_derivs t ht γ hγ x hx θ j
  interval_cases r
  · have h0 : (fun y => weight D χ u 0 I (t,χ.symm y) θ) = fun _ => 1 :=
      funext fun y => Finset.prod_empty
    rw [h0]
    exact const_derivs (by simpa using hK) γ x
  · have h1 : (fun y => weight D χ u 1 I (t,χ.symm y) θ) = fun y =>
        (Fin.cons 0 (fun i => normalComponent D χ u i (t,χ.symm y) θ) : Fin 4 → ℝ) (I 0) :=
      funext fun y => Fin.prod_univ_one _
    rw [h1]
    exact hc (I 0)

/-- The fields on the slice at time `t` satisfy the hypotheses of the slice estimate. -/
theorem slice_fields (b : ExteriorBounds D χ u K R₀ E) (hK : 1 ≤ K) (ht : t ∈ J.carrier)
    (hr : r ≤ 1) (I : Fin r → Fin 4) :
    SliceFields K R₀ E (fun z => remainder χ u (t,z.1) z.2)
      (fun z => box D (atAngle u z.2) (t,χ.symm z.1))
      (fun z => opticalLapse D u (t,χ.symm z.1) z.2 - 1)
      (fun z => weight D χ u r I (t,χ.symm z.1) z.2) := by
  have hφ : ContDiffOn ℝ ∞ (fun x : Space => (t,x)) (outside R₀) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hm := P.slice_maps ht
  have h1 : JointOn (outside R₀) fun z : Space × Sphere => remainder χ u (t,z.1) z.2 :=
    P.remainder_joint.base hφ hm
  have h2 : JointOn (outside R₀) fun z : Space × Sphere =>
      box D (atAngle u z.2) (base χ (t,z.1)) := P.wave_joint.base hφ hm
  have h3 : JointOn (outside R₀) fun z : Space × Sphere =>
      opticalLapse D u (base χ (t,z.1)) z.2 := P.lapse_joint.base hφ hm
  have h4 : JointOn (outside R₀) fun z : Space × Sphere =>
      weight D χ u r I (base χ (t,z.1)) z.2 := (P.weight_joint r I).base hφ hm
  refine ⟨h1,h2,h3.sub (jointOn_base (contDiffOn_const (c := (1:ℝ)))),h4,b.defect_le t ht,
    b.phase_le t ht,b.angular_le t ht,b.wave_le t ht,b.defect_derivs t ht,?_⟩
  exact fun γ hγ x hx θ => weight_derivs b hK ht hr I hγ hx θ

omit [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] in
theorem slice_cutoff (hq : ExteriorCutoff χ B R₁ q) :
    SliceCutoff B R₀ R₁ fun y => q (χ.symm y) := by
  refine ⟨?_,fun x hx h => ?_,fun γ hγ x hx => hq.bound γ hγ x (P.range ▸ hx)⟩
  · rw [← P.range]
    exact contMDiffOn_iff_contDiffOn.mp
      (hq.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas P.chart))
  · have h1 := (hq.support _ h).2
    rwa [χ.right_inv (P.range ▸ hx)] at h1

/-- The components of the operator are the integrals of the slice estimate. -/
theorem operator_slice (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (d : AnnulusDatum s₀ s₁ h) (m r : ℕ)
    (I : Fin r → Fin 4) (ht : t ∈ J.carrier) (x : Space) :
    operator D u q m r h (t,χ.symm x) (fun k => slabFrame D χ (t,χ.symm x) (I k)) =
      ∫ ξ in annulus s₀ s₁, sliceWave (fun z => remainder χ u (t,z.1) z.2)
        (amplitude (fun y => q (χ.symm y)) (fun z => box D (atAngle u z.2) (t,χ.symm z.1))
          (fun z => opticalLapse D u (t,χ.symm z.1) z.2 - 1)
          (fun z => weight D χ u r I (t,χ.symm z.1) z.2) m) t x ξ * h ξ := by
  rw [P.operator_apply hq d m r (p := (t,χ.symm x)) ht,synthesis]
  simp only [symbol_component]
  have h0 : ∀ ξ, ξ ∉ annulus s₀ s₁ → integrand (fun θ => u (t,χ.symm x,θ)) (fun θ =>
      scalarSymbol D u q m (t,χ.symm x) θ * (weight D χ u r I (t,χ.symm x) θ : ℂ)) h ξ = 0 := by
    intro ξ hξ
    have h1 : h ξ = 0 := not_not.mp fun h2 => hξ (d.support ξ h2)
    rw [integrand,h1,mul_zero,zero_smul,ite_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine setIntegral_congr_fun (annulus_closed s₀ s₁).measurableSet fun ξ hξ => ?_
  have hp : slicePhase (fun z => remainder χ u (t,z.1) z.2) t x ξ =
      ‖ξ‖ * u (t,χ.symm x,radial ξ) := by
    have h1 : ⟪x,ξ⟫ = ‖ξ‖ * ⟪x,(radial ξ).val⟫ := by
      conv_lhs => rw [← radial_scale ξ]
      exact real_inner_smul_right _ _ _
    rw [slicePhase,h1]
    simp only [remainder]
    ring
  simp only [integrand,if_neg (d.ne_zero hξ),sliceWave,hp,unit_eq,amplitude,scalarSymbol,
    smul_eq_mul]
  ring

end ExteriorPhase

end Curvature.Optical.Lapse.FixedExterior
