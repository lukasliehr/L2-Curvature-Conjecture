import Curvature.Strategy.Provisional.RowContinuity.Rays

/-!
# Increments of the terms of the running rows

For `st:fd152-4:row-continuity`. Over `[r,r']` with `Δ = r'-r` the running norms on the rays grow by
at most `M√Δ` and the bulk norms by at most `M₂√Δ`, since `n ≤ 1`. The running suprema of `|τ|` and
`|b-1|` grow by at most `2M²Δ`, by comparison of every point with the point at time `r` on its ray.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaL nablaP)
open Aggregation.PrefixData (chi_joint zeta_joint joint_derivatives joint_length)
open Optical
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau)

variable {S Λ : ℝ}

/-- The assumptions of `st:fd152-4:row-continuity`. The real `M₂` bounds the six section norms of
`𝓔 = (χ,ζ,∇_Pχ,∇_Pζ,∇_L^Pχ,∇_L^Pζ)`, the real `M ≥ 1` bounds the lengths of `χ,d,κ̄,ζ,τ,b-1`, and
the finite number `C₀` bounds the norms of `χ,ζ` in `L²(dA₀)` and `L⁴(dA₀)` on the initial
sections. -/
structure RowAssumptions (T : TransportedDatum S) (M₂ M : ℝ) (C₀ : ℝ≥0∞) : Prop where
  nonneg : 0 ≤ M₂
  one : 1 ≤ M
  finite : C₀ < ⊤
  slices : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), ∀ t ∈ Icc 0 S, ∀ f ∈ T.jets σ,
    eLpNorm (fun x => (T.phase σ).size (t,x) θ (f.2 (t,x) θ)) 2 (faceArea T σ θ c t) ≤
      ENNReal.ofReal M₂
  lengths : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space,
    (∀ i, rayLengths T σ θ i (t,x) ≤ M) ∧ |tau (T.phase σ) (t,x) θ| ≤ M ∧
      |T.b σ (t,x) θ - 1| ≤ M
  caps : ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
    (capNorm T σ θ c 2 (chiField T σ θ) ≤ C₀ ∧ capNorm T σ θ c 4 (chiField T σ θ) ≤ C₀) ∧
      capNorm T σ θ c 2 (zetaField T σ θ) ≤ C₀ ∧ capNorm T σ θ c 4 (zetaField T σ θ) ≤ C₀

namespace RowContinuity

variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {c r r' M₂ M : ℝ} {C₀ : ℝ≥0∞}
    {γ : ℝ → Space} {k : ℕ} {F : SlotField k}

/-! ### The ray norms -/

/-- The ray norm of a field with length at most `M` grows by at most `M√Δ`. -/
theorem rayNorm_append (hM : 0 ≤ M) (h0 : 0 ≤ r) (hr : r ≤ r') (hS : r' ≤ S)
    (hF : ∀ t ∈ Icc 0 S, ∀ x : Space, fieldLength T σ θ F (t,x) ≤ M) :
    rayNorm T σ θ c r' F ≤ rayNorm T σ θ c r F + ENNReal.ofReal (M*√(r'-r)) := by
  refine iSup₂_le fun γ hγ => ?_
  refine (norm_append (fun t => (T.phase σ).size (t,γ t) θ (F (t,γ t))) h0 hr).trans
    (add_le_add (le_iSup₂_of_le γ hγ le_rfl) (norm_interval hr hM fun s hs => ?_))
  rw [abs_of_nonneg (AngularGeometry.PositivePhase.size_nonneg _ _)]
  exact hF s ⟨h0.trans hs.1,hs.2.trans hS⟩ _

/-! ### The pointwise suprema -/

/-- The common modulus `2M²|t-t'|` of `τ` and `b` on a ray. -/
theorem ray_modulus (h : UniformDatum T Λ) (H : RowAssumptions T M₂ M C₀) (hγ : IsRay T σ θ c γ)
    {t t' : ℝ} (ht : t ∈ Icc 0 S) (ht' : t' ∈ Icc 0 S) :
    |tau (T.phase σ) (t,γ t) θ - tau (T.phase σ) (t',γ t') θ| ≤ 2*M^2*|t-t'| ∧
      |T.b σ (t,γ t) θ - T.b σ (t',γ t') θ| ≤ 2*M^2*|t-t'| := by
  have hM := H.one
  have hn (s : ℝ) (hs : s ∈ Icc 0 S) : 0 ≤ T.slab.n (s,γ s) ∧ T.slab.n (s,γ s) ≤ 1 :=
    ⟨by linarith [(h.lapse s hs (γ s)).1],(h.lapse s hs (γ s)).2⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 S) : |((T.phase σ).jet (s,γ s) θ).d| ≤ M :=
    (defect_length (T := T) (σ := σ) (θ := θ) (s,γ s)).symm.trans_le ((H.lengths σ θ s hs _).1 1)
  constructor
  · refine (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2*M^2)
      (f := fun s => tau (T.phase σ) (s,γ s) θ) (fun s hs => trace_deriv hγ hs)
      (fun s hs => ?_) ht' ht
    have h₁ : (T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s)) ≤ M := (H.lengths σ θ s hs _).1 0
    have h₂ : 0 ≤ (T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s)) :=
      AngularGeometry.PositivePhase.size_nonneg _ _
    have h₃ := (H.lengths σ θ s hs (γ s)).2.1
    rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg (hn s hs).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hn s hs).2).trans ((abs_add_le _ _).trans ?_)
    rw [abs_of_nonneg (sq_nonneg _),abs_mul,two_mul,sq M]
    exact add_le_add (by nlinarith) (mul_le_mul (hd s hs) h₃ (abs_nonneg _) (by linarith))
  · refine (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2*M^2)
      (f := fun s => T.b σ (s,γ s) θ) (fun s hs => lapse_deriv hγ hs) (fun s hs => ?_) ht' ht
    have h₁ : |T.b σ (s,γ s) θ| ≤ 2*M := by
      have := (abs_le.mp (H.lengths σ θ s hs (γ s)).2.2)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_mul,abs_of_nonneg (hn s hs).1]
    refine (mul_le_of_le_one_left (by positivity) (hn s hs).2).trans ?_
    refine (mul_le_mul h₁ (hd s hs) (abs_nonneg _) (by linarith)).trans_eq ?_
    ring

/-- A running supremum has the modulus of the function along the rays. -/
theorem pointSup_append {m : Event → ℝ} {δ : ℝ} (h : UniformDatum T Λ) (h0 : 0 ≤ r) (hr : r ≤ r')
    (hS : r' ≤ S) (hδ : 0 ≤ δ)
    (hm : ∀ γ, IsRay T σ θ c γ → ∀ t ∈ Icc r r', |m (t,γ t) - m (r,γ r)| ≤ δ) :
    pointSup T σ θ c r' m ≤ pointSup T σ θ c r m + ENNReal.ofReal δ := by
  refine iSup₂_le fun p hp => ?_
  obtain ⟨t,x⟩ := p
  obtain ht | ht := le_total t r
  · exact le_add_right (le_iSup₂_of_le (f := fun p (_ : p ∈ faceSet T σ θ c r) =>
      ENNReal.ofReal |m p|) (t,x) ⟨⟨hp.1.1,ht⟩,hp.2⟩ le_rfl)
  · obtain ⟨γ,hγ,rfl,-⟩ := h.exists_ray (c := c) (t := t) (x := x)
      ⟨hp.1.1,hp.1.2.trans hS⟩ hp.2
    have h₁ : (r,γ r) ∈ faceSet T σ θ c r :=
      ⟨⟨h0,le_rfl⟩,h.ray_mem hγ ⟨h0,hr.trans hS⟩⟩
    have h₂ : |m (t,γ t)| ≤ |m (r,γ r)| + δ := by
      have := hm γ hγ t ⟨ht,hp.1.2⟩
      linarith [abs_sub_abs_le_abs_sub (m (t,γ t)) (m (r,γ r))]
    refine (ENNReal.ofReal_le_ofReal h₂).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) hδ]
    exact add_le_add (le_iSup₂_of_le (f := fun p (_ : p ∈ faceSet T σ θ c r) =>
      ENNReal.ofReal |m p|) (r,γ r) h₁ le_rfl) le_rfl

/-! ### The bulk norms -/

/-- The square of a bulk norm as an integral over the sections and then in time. -/
theorem bulk_square (hr : r ≤ S)
    (hF : ContinuousOn (fun p => (T.phase σ).size p θ (F p)) (Icc 0 S ×ˢ univ)) :
    bulkNorm T σ θ c r 2 F ^ 2 = ∫⁻ t in Icc 0 r, ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) *
      ENNReal.ofReal |(T.phase σ).size (t,x) θ (F (t,x))| ^ 2 ∂faceArea T σ θ c t := by
  classical
  have hs : MeasurableSet (Icc 0 S ×ˢ univ : Set Event) := box_measurable S
  let g : Event → ℝ := (Icc 0 S ×ˢ univ).indicator fun p => (T.phase σ).size p θ (F p)
  have hg : Measurable g := by
    have h₀ := hF.measurable_piecewise (g := 0) continuousOn_const hs
    exact Eq.mp (congrArg Measurable (piecewise_eq_indicator (s := Icc 0 S ×ˢ univ)
      (f := fun p => (T.phase σ).size p θ (F p)))) h₀
  have he (p : Event) (hp : p.1 ∈ Icc 0 S) : g p = (T.phase σ).size p θ (F p) :=
    indicator_of_mem (show p ∈ Icc 0 S ×ˢ univ from ⟨hp,mem_univ _⟩) _
  rw [bulkNorm,sq_norm]
  have h₁ : ∫⁻ p, ENNReal.ofReal |(T.phase σ).size p θ (F p)| ^ 2 ∂faceMeasure T σ θ c r =
      ∫⁻ p, ENNReal.ofReal |g p| ^ 2 ∂faceMeasure T σ θ c r := by
    refine lintegral_congr_ae ?_
    filter_upwards [faceMeasure_ae T σ θ c (r := r)] with p hp
    rw [he p hp.1]
  have h₂ : Measurable fun p => ENNReal.ofReal |g p| ^ 2 :=
    (continuous_abs.measurable.comp hg).ennreal_ofReal.pow_const 2
  rw [h₁,lintegral_faceMeasure T σ θ c hr h₂]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr fun x => ?_
  rw [he (t,x) ⟨ht.1,ht.2.trans hr⟩]

/-- A bulk norm grows by at most `M₂√Δ` if `M₂` bounds the norms on the sections. -/
theorem bulk_append (h : UniformDatum T Λ) (hM : 0 ≤ M₂) (h0 : 0 ≤ r) (hr : r ≤ r') (hS : r' ≤ S)
    (hF : ContinuousOn (fun p => (T.phase σ).size p θ (F p)) (Icc 0 S ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 S, eLpNorm (fun x => (T.phase σ).size (t,x) θ (F (t,x))) 2
      (faceArea T σ θ c t) ≤ ENNReal.ofReal M₂) :
    bulkNorm T σ θ c r' 2 F ≤ bulkNorm T σ θ c r 2 F + ENNReal.ofReal (M₂*√(r'-r)) := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  have h₁ : ∫⁻ t in Icc r r', ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) *
      ENNReal.ofReal |(T.phase σ).size (t,x) θ (F (t,x))| ^ 2 ∂faceArea T σ θ c t ≤
        ENNReal.ofReal (M₂*√(r'-r)) ^ 2 := by
    have h₂ : ∀ t ∈ Icc r r', ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) *
        ENNReal.ofReal |(T.phase σ).size (t,x) θ (F (t,x))| ^ 2 ∂faceArea T σ θ c t ≤
          ENNReal.ofReal M₂ ^ 2 := by
      intro t ht
      have ht' : t ∈ Icc 0 S := ⟨h0.trans ht.1,ht.2.trans hS⟩
      refine le_trans ?_ (pow_le_pow_left' (hb t ht') 2)
      rw [sq_norm]
      exact lintegral_mono fun x => mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
        (h.lapse t ht' x).2)
    refine (setLIntegral_mono' measurableSet_Icc h₂).trans_eq ?_
    rw [setLIntegral_const,Real.volume_Icc,← ENNReal.ofReal_pow hM,← ENNReal.ofReal_pow
      (by positivity),mul_pow,Real.sq_sqrt (sub_nonneg.mpr hr),ENNReal.ofReal_mul (sq_nonneg _)]
  rw [bulk_square hS hF,← Icc_union_Icc_eq_Icc h0 hr]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [← bulk_square (hr.trans hS) hF,add_sq]
  refine (add_le_add le_rfl h₁).trans ?_
  gcongr
  exact le_self_add

end RowContinuity
end Curvature.Strategy.Provisional
