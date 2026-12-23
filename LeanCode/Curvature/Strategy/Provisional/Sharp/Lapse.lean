import Curvature.Strategy.Provisional.Frame.Energies
import Curvature.Strategy.Provisional.Ordinary.LapseBounds

/-!
# The lapse on a graph face

For Lemma `st:fd152-2:sharp`. The lapse size of `st:fd112-2:prefix` on a level of the graph branch
is the sum of the pointwise bound of `|∇n|` and of the section norms of `st:fd152-2:lapse-bounds`,
with the full tensor lengths on the slices. The two lapse bounds therefore cost `2C_ℓm`.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat.Parameter (Time)
open NormalFoliation (sliceHessian)
open Optical
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event Sign)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- On the linear chart the covariant Hessian is given by the slice formula. -/
theorem slice_hessian {g : BilinearField 𝓘(ℝ,Space) Space} (hg : IsRiemannian 𝓘(ℝ,Space) g)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    letI := tangent_finite 𝓘(ℝ,Space) x
    Tensor.hessian Initial.basis hg.toSmoothMetric f x =
      Tensor.ofBilinear (sliceHessian (E := Space) g f x).toBilinForm := by
  have hf₂ : ContMDiffOn 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) 2 f univ :=
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiff.contMDiffOn
  rw [Green.hessian_tensor hg.toSmoothMetric Initial.basis isOpen_univ hf₂ (mem_univ x)]
  refine congrArg (fun B : Space →L[ℝ] Space →L[ℝ] ℝ => Tensor.ofBilinear B.toBilinForm) ?_
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hl := Green.lowered_derivative_chart hg.toSmoothMetric Lapse.Labels.ident_mem
    (mem_univ x : x ∈ Lapse.Labels.ident.source) isOpen_univ hf₂ (mem_univ x) v w
  rw [Lapse.Labels.coefficients_ident,Lapse.Labels.coefficients_ident] at hl
  exact hl

/-- The derivative `Tn` in the adapted frame is `n⁻¹∂_tn`. -/
theorem lapse_time {S d : ℝ} (G : Geometry S d) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    G.dT G.n (t,x) = (G.n (t,x))⁻¹ * derivWithin (fun r => G.n (r,x)) (Icc 0 S) t := by
  have hz : ((t,x) : ℝ × Space) ∈ slab S := ⟨ht,mem_univ _⟩
  have hd := (G.lapse_smooth.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun r : ℝ => ((r,x) : ℝ × Space)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ x)
  have hm : MapsTo (fun r : ℝ => ((r,x) : ℝ × Space)) (Icc 0 S) (slab S) :=
    fun _ hr => ⟨hr,mem_univ _⟩
  have h₁ := (hd.comp_hasDerivWithinAt t hc hm).derivWithin
    (uniqueDiffOn_Icc G.length t ht)
  have h₂ : G.T (t,x) = (G.n (t,x))⁻¹ • ((1:ℝ),(0:Space)) := by
    rw [Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
    rfl
  change fderivWithin ℝ G.n (slab S) (t,x) (G.T (t,x)) = _
  rw [h₂,map_smul,smul_eq_mul]
  exact congrArg _ h₁.symm

namespace PrefixLabels

section Branch
variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
  (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere)

/-- The length of `∇n` on the slices of the branch. -/
theorem branch_spatial {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    (L.branch H σ θ).spatialLength (t,x) =
      (T.slab.riemannian t ht).differentialNorm (fun y => T.slab.n (t,y)) x :=
  Green.Acceleration.length_eq (T.slab.riemannian t ht) (fun y => T.slab.n (t,y)) x

/-- The length of `∇²n` on the slices of the branch. -/
theorem branch_hessian (t : Time S) (x : Space) : (L.branch H σ θ).hessianLength t x =
    Green.LogLapse.P (T.slab.riemannian t t.2) (fun y => T.slab.n (t,y)) x := by
  letI := tangent_finite 𝓘(ℝ,Space) x
  exact congrArg (Tensor.metricNorm ((T.slab.riemannian t t.2).flat x))
    (slice_hessian (T.slab.riemannian t t.2) ((slab_lapse_smooth T).spatial t.2) x).symm

theorem branch_area (c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ((L.branch H σ θ).geometry c).area t = volume.withDensity fun y : R₂ =>
      ENNReal.ofReal ((L.graphChart σ θ).density (t,(c,y))) := by
  refine congrArg (fun f : R₂ → ℝ≥0∞ => volume.withDensity f) (funext fun y => ?_)
  refine congrArg ENNReal.ofReal ?_
  change √(((L.branch H σ θ).geometry c).gram (t,y)).det = _
  rw [L.branch_gram H σ θ c (z := (t,y)) ⟨ht,mem_univ _⟩]
  rfl

end Branch

section Geometry
variable {S Λ D d : ℝ} {G : Geometry S d} {h : UniformDatum G.transported Λ}
  {o : G.transported.slab.Oriented} (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign)
  (θ : Sphere) (c : ℝ)

/-- The section norms of the branch are the ones of `st:fd152-2:lapse-bounds`. -/
theorem branch_section (t : Time S) :
    eLpNorm (fun y => (L.branch H σ θ).spatialLength
        (((L.branch H σ θ).geometry c).Φ (t,y))) 2 (((L.branch H σ θ).geometry c).area t) +
      eLpNorm (fun y => (L.branch H σ θ).hessianLength t ((L.branch H σ θ).face c (t,y))) 2
        (((L.branch H σ θ).geometry c).area t) +
      eLpNorm (fun y => (L.branch H σ θ).normalTime
        (((L.branch H σ θ).geometry c).Φ (t,y))) 4 (((L.branch H σ θ).geometry c).area t) =
      lapseSection G σ θ c t := by
  have hs : ContDiffOn ℝ ∞ G.n (slab S) := G.lapse_smooth
  have ha (m : Space → ℝ) (m' : R₂ → ℝ) (q : ℝ≥0∞)
      (hm : ∀ y, m' y = m ((L.graphChart σ θ).X (t.val,(c,y)))) :
      eLpNorm m' q (((L.branch H σ θ).geometry c).area t) =
        eLpNorm m q (faceArea G.transported σ θ c t) := by
    rw [L.branch_area H σ θ c t.2,(L.graphChart σ θ).eLpNorm_faceArea c t.2 m q,funext hm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (ha _ _ 2 fun y => ?_) (ha _ _ 2 fun y => ?_))
    (ha _ _ 4 fun y => ?_)
  · exact (L.branch_spatial H σ θ t.2 _).trans (leaf_lengths G.toFramed hs t.2 _).1.symm
  · exact (L.branch_hessian H σ θ t _).trans (leaf_lengths G.toFramed hs t.2 _).2.symm
  · exact (lapse_time G t.2 _).symm

/-- The two lapse bounds give the third field of the prefix with the constant `2C`. -/
theorem branch_lapse {C m : ℝ} (hB : LapseBounds G C m) (hm : 0 ≤ m) :
    (L.branch H σ θ).lapseSize c ≤ ENNReal.ofReal (2*C*m) := by
  have h₀ : 0 ≤ C*m := mul_nonneg (zero_le_one.trans hB.one) hm
  have h₁ : (L.branch H σ θ).ambientSize ≤ ENNReal.ofReal (C*m) := by
    refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
    refine (L.branch_spatial H σ θ hp.1 p.2).trans_le ?_
    exact (leaf_lengths G.toFramed G.lapse_smooth hp.1 p.2).1.symm.trans_le (hB.gradient hm hp)
  have h₂ : ⨆ t : Time S, lapseSection G σ θ c t ≤ ENNReal.ofReal (C*m) :=
    iSup_le fun t => hB.at_time σ θ c t.2
  rw [show 2*C*m = C*m + C*m by ring,ENNReal.ofReal_add h₀ h₀]
  exact add_le_add h₁ ((iSup_congr fun t => L.branch_section H σ θ c t).trans_le h₂)

end Geometry
end PrefixLabels
end Curvature.Strategy.Provisional
