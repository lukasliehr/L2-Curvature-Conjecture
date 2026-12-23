import Curvature.ProductSlab.Impulse.FrameFields

/-!
# Framed normal products

The geometric part of Definition `st:fm163-1:bands`. On `[0,S] × ℝ³` with `0 ≤ S ≤ 1` there are a
positive lapse, spatial metrics, a smooth spatial orthonormal frame and two families of phases. All
fields are smooth up to the time faces, and for `S = 0` on the single slice. The derivatives `e_iv`
are derivatives on the slices. The measure `dℳ` has the density `n√det g`, which gives
`dℳ = n dt dμ_t`.
-/

open Filter Matrix MeasureTheory Set Manifold
open scoped ContDiff ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Chart (Form christoffel)
open Optical.NormalizedPhase.Interval (incl)
open Restart.Completed (Positive IsPositiveOn isPositiveOn_of density leafVolume length)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- Joint smoothness of a family `u_ω` on `[0,S] × ℝ³` in the point and in `ω`, up to the time
faces. For `S = 0` this is smoothness on the single slice. -/
def JointlySmooth (S : ℝ) (u : Sphere → Point 3 → ℝ) : Prop :=
  (∀ h : 0 < S, SmoothScalar (Optical.NormalizedPhase.Interval.model.prod (𝓡 2))
    fun q : (Time.Domain.closedInterval h × Space) × Sphere => u q.2 (incl q.1)) ∧
  (S = 0 → SmoothScalar (𝓘(ℝ,Space).prod (𝓡 2)) fun q : Space × Sphere => u q.2 (0,q.1))

/-- A smooth normal product `[0,S] × ℝ³` with lapse n, spatial metric g, orthonormal frame `e_i` and
phases `u_{σ,ω}`. -/
structure Product (S : ℝ) where
  nonneg : 0 ≤ S
  le_one : S ≤ 1
  n : Point 3 → ℝ
  g : Point 3 → Matrix (Fin 3) (Fin 3) ℝ
  e : Fin 3 → Point 3 → Space
  u : Sign → Sphere → Point 3 → ℝ
  smooth_n : ContDiffOn ℝ ∞ n (strip 0 S)
  smooth_g : ContDiffOn ℝ ∞ g (strip 0 S)
  smooth_e : ∀ i, ContDiffOn ℝ ∞ (e i) (strip 0 S)
  smooth_u : ∀ σ, JointlySmooth S (u σ)
  lapse_pos : ∀ {p}, p ∈ strip 0 S → 0 < n p
  posDef : ∀ {p}, p ∈ strip 0 S → (g p).PosDef
  orthonormal : ∀ {p}, p ∈ strip 0 S → ∀ i j,
    RicciCoordinates.form (g p) (e i p) (e j p) = if i = j then 1 else 0

section Strip

variable {S : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : Point 3 → V}

/-- The slices of a smooth function are smooth. -/
theorem slice_smooth (hv : ContDiffOn ℝ ∞ v (strip 0 S)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ fun x : Space => v (t,x) :=
  contDiffOn_univ.mp (hv.comp (f := fun x : Space => ((t,x) : Point 3)) (by fun_prop)
    fun x _ => ⟨ht,mem_univ x⟩)

/-- The spatial derivative of a smooth function is smooth, for any length of the interval. -/
theorem spatial_smooth (hv : ContDiffOn ℝ ∞ v (strip 0 S)) :
    ContDiffOn ℝ ∞ (fun p : Point 3 => fderiv ℝ (fun y => v (p.1,y)) p.2) (strip 0 S) := by
  intro p hp
  have hj : ContDiffOn ℝ ∞ (fun q : Point 3 × Space => v (q.1.1,q.2)) (strip 0 S ×ˢ univ) :=
    hv.comp (f := fun q : Point 3 × Space => ((q.1.1,q.2) : Point 3)) (by fun_prop)
      fun q hq => ⟨hq.1.1,mem_univ _⟩
  have h := ContDiffWithinAt.fderivWithin (f := fun (q : Point 3) (y : Space) => v (q.1,y))
    (g := fun q : Point 3 => q.2) (t := univ) (m := ∞) (hj (p,p.2) ⟨hp,mem_univ _⟩)
    contDiffWithinAt_snd uniqueDiffOn_univ le_rfl hp fun _ _ => mem_univ _
  simpa only [fderivWithin_univ] using h

theorem strip_measurable (S : ℝ) : MeasurableSet (strip 0 S) :=
  measurableSet_Icc.prod MeasurableSet.univ

end Strip

namespace Product

variable {S : ℝ} (P : Product S)

/-- The metric of the slice through p as a bilinear form. -/
def leaf (p : Point 3) : Form Space := RicciCoordinates.form (P.g p)

/-- The density `n√det g` of `dℳ`. -/
def ρ (p : Point 3) : ℝ := P.n p * √(P.g p).det

/-- The volume `dμ_t` of the slices. -/
def μ (t : ℝ) : Measure Space := leafVolume fun x => P.leaf (t,x)

/-- The volume `dℳ` on a set. -/
def volumeOn (D : Set (Point 3)) : Measure (Point 3) :=
  (volume.restrict D).withDensity fun p => ENNReal.ofReal (P.ρ p)

/-- The volume `dℳ` of the closed slab. -/
abbrev vol : Measure (Point 3) := P.volumeOn (strip 0 S)

section Geometry

theorem leaf_smooth : ContDiffOn ℝ ∞ P.leaf (strip 0 S) := by
  change ContDiffOn ℝ ∞ (fun p => RicciCoordinates.form (P.g p)) (strip 0 S)
  unfold RicciCoordinates.form
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (smooth_entry P.smooth_g i j).smul contDiffOn_const

theorem leaf_apply (p : Point 3) (v w : Space) : P.leaf p v w = v.ofLp ⬝ᵥ P.g p *ᵥ w.ofLp := by
  rw [leaf,RicciCoordinates.form_apply]
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {p : Point 3} (hp : p ∈ strip 0 S)
include hp

theorem leaf_positive : Positive (P.leaf p) where
  symm := RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp (P.posDef hp).1)
  pos v hv := by
    rw [P.leaf_apply]
    have h := (P.posDef hp).dotProduct_mulVec_pos (x := v.ofLp)
      fun h => hv (WithLp.ofLp_injective _ h)
    rwa [star_trivial] at h

theorem density_pos : 0 < P.ρ p :=
  mul_pos (P.lapse_pos hp) (Real.sqrt_pos.mpr (P.posDef hp).det_pos)

theorem leaf_density : density (P.leaf p) = √(P.g p).det := by
  have h := P.leaf_positive hp
  refine (metricDensity_of_positive (EuclideanSpace.basisFun (Fin 3) ℝ) h.symm h.pos).trans ?_
  change √(Chart.gram (P.leaf p) (RicciCoordinates.basis 3)).det = _
  rw [leaf,RicciCoordinates.gram_form]

omit hp in
theorem slice_metric {t : ℝ} (ht : t ∈ Icc 0 S) : IsPositiveOn (fun x => P.leaf (t,x)) univ :=
  isPositiveOn_of isOpen_univ (slice_smooth P.leaf_smooth ht).contDiffOn
    (fun _ _ => (P.leaf_positive ⟨ht,mem_univ _⟩).symm)
    fun _ _ => (P.leaf_positive ⟨ht,mem_univ _⟩).pos

omit hp in
theorem density_smooth : ContDiffOn ℝ ∞ P.ρ (strip 0 S) :=
  P.smooth_n.mul ((smooth_det P.smooth_g).sqrt fun _ hp => (P.posDef hp).det_pos.ne')

/-- The frame of the slice as a basis. -/
theorem exists_basis : ∃ b : Module.Basis (Fin 3) ℝ Space, (∀ i, b i = P.e i p) ∧
    Observer.OrthoFrame (P.leaf p).toBilinForm b := by
  have hi : LinearIndependent ℝ fun i => P.e i p := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := congrArg (fun w => P.leaf p w (P.e i p)) hc
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,map_zero,
      _root_.zero_apply] at h
    have h' (j : Fin 3) : P.leaf p (P.e j p) (P.e i p) = if j = i then 1 else 0 :=
      P.orthonormal hp j i
    simpa only [h',mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have hb (i : Fin 3) : b i = P.e i p :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi (by simp)) i
  exact ⟨b,hb,fun i j => by rw [hb,hb]; exact P.orthonormal hp i j⟩

end Geometry

section Derivatives

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W]

/-- The derivative `e_iv` on the slices. -/
def d (i : Fin 3) (v : Point 3 → V) (p : Point 3) : V := fderiv ℝ (fun y => v (p.1,y)) p.2 (P.e i p)

/-- The array `dv = (e_iv)_i` with the Euclidean length. -/
def grad (v : Point 3 → V) (p : Point 3) : PiLp 2 fun _ : Fin 3 => V :=
  WithLp.toLp 2 fun i => P.d i v p

/-- The array `d²v = (e_ie_jv)_{i,j}` with the Euclidean length. -/
def grad₂ (v : Point 3 → V) (p : Point 3) : PiLp 2 fun _ : Fin 3 × Fin 3 => V :=
  WithLp.toLp 2 fun i => P.d i.1 (P.d i.2 v) p

theorem grad_apply (v : Point 3 → V) (p : Point 3) (i : Fin 3) : P.grad v p i = P.d i v p := rfl

theorem grad₂_apply (v : Point 3 → V) (p : Point 3) (i j : Fin 3) :
    P.grad₂ v p (i,j) = P.d i (P.d j v) p := rfl

/-- The field `∇_{e_i}e_k` of the slice connection. -/
def covariant (i k : Fin 3) (p : Point 3) : Space :=
  P.d i (P.e k) p + christoffel (fun y => P.leaf (p.1,y)) p.2 (P.e i p) (P.e k p)

/-- The spatial connection slots `(A_i)_{rj} = g(∇_{e_i}e_j,e_r)`. -/
def connection (i r j : Fin 3) (p : Point 3) : ℝ := P.leaf p (P.covariant i j p) (P.e r p)

variable {v w : Point 3 → V} (hv : ContDiffOn ℝ ∞ v (strip 0 S))
    (hw : ContDiffOn ℝ ∞ w (strip 0 S)) {p : Point 3} (hp : p ∈ strip 0 S) (i : Fin 3)

include hv in
theorem d_smooth : ContDiffOn ℝ ∞ (P.d i v) (strip 0 S) :=
  (spatial_smooth hv).clm_apply (P.smooth_e i)

include hv in
theorem grad_smooth : ContDiffOn ℝ ∞ (P.grad v) (strip 0 S) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => V).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => P.d_smooth hv i)

include hv in
theorem grad₂_smooth : ContDiffOn ℝ ∞ (P.grad₂ v) (strip 0 S) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 × Fin 3 => V).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => P.d_smooth (P.d_smooth hv i.2) i.1)

include hv hp in
theorem slice_differentiable : DifferentiableAt ℝ (fun y => v (p.1,y)) p.2 :=
  (slice_smooth hv hp.1).contDiffAt.differentiableAt (by simp)

include hv hw hp in
theorem d_add : P.d i (fun q => v q + w q) p = P.d i v p + P.d i w p := by
  have h : fderiv ℝ (fun y => v (p.1,y) + w (p.1,y)) p.2 =
      fderiv ℝ (fun y => v (p.1,y)) p.2 + fderiv ℝ (fun y => w (p.1,y)) p.2 :=
    fderiv_add (slice_differentiable hv hp) (slice_differentiable hw hp)
  rw [d,h]
  rfl

include hv hp in
/-- Bounded real linear maps commute with the frame derivatives. -/
theorem d_clm (L : V →L[ℝ] W) : P.d i (fun q => L (v q)) p = L (P.d i v p) := by
  have h : fderiv ℝ (fun y => L (v (p.1,y))) p.2 = L.comp (fderiv ℝ (fun y => v (p.1,y)) p.2) :=
    (L.hasFDerivAt.comp p.2 (slice_differentiable hv hp).hasFDerivAt).fderiv
  rw [d,h]
  rfl

theorem d_sum {ι : Type*} (s : Finset ι) {f : ι → Point 3 → V}
    (hf : ∀ a ∈ s, ContDiffOn ℝ ∞ (f a) (strip 0 S)) {p : Point 3} (hp : p ∈ strip 0 S)
    (i : Fin 3) : P.d i (fun q => ∑ a ∈ s, f a q) p = ∑ a ∈ s, P.d i (f a) p := by
  have h : fderiv ℝ (fun y => ∑ a ∈ s, f a (p.1,y)) p.2 =
      ∑ a ∈ s, fderiv ℝ (fun y => f a (p.1,y)) p.2 :=
    fderiv_fun_sum fun a ha => slice_differentiable (hf a ha) hp
  rw [d,h,_root_.sum_apply]
  rfl

/-- The derivative only depends on the values on the slices of the slab. -/
theorem d_congr {v w : Point 3 → V} (h : EqOn v w (strip 0 S)) {p : Point 3} (hp : p ∈ strip 0 S)
    (i : Fin 3) : P.d i v p = P.d i w p := by
  have he : (fun y : Space => v (p.1,y)) = fun y => w (p.1,y) :=
    funext fun y => h ⟨hp.1,mem_univ y⟩
  rw [d,d,he]

include hp in
/-- The length of `(e_iv)_i` is the length of the covector dv for the metric of the slice. -/
theorem norm_grad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Point 3 → H) :
    ‖P.grad v p‖ = length (P.leaf p) (fderiv ℝ (fun y => v (p.1,y)) p.2) := by
  obtain ⟨b,hb,ho⟩ := P.exists_basis hp
  rw [Restart.Completed.length_values ho]
  refine congrArg norm (congrArg (WithLp.toLp 2) (funext fun i => ?_))
  rw [hb]
  rfl

include hp in
/-- The connection slots are skew in r and j. -/
theorem connection_skew (i r j : Fin 3) : P.connection i r j p = -P.connection i j r p := by
  have h := (P.slice_metric hp.1).toIsMetricOn.vector_compatible (mem_univ p.2) (P.e i p)
    (slice_differentiable (P.smooth_e j) hp) (slice_differentiable (P.smooth_e r) hp)
  have hc : (fun y : Space => P.leaf (p.1,y) (P.e j (p.1,y)) (P.e r (p.1,y))) =
      fun _ => if j = r then 1 else 0 :=
    funext fun y => P.orthonormal (p := (p.1,y)) ⟨hp.1,mem_univ y⟩ j r
  rw [hc,fderiv_const_apply,_root_.zero_apply] at h
  rw [connection,connection,eq_neg_iff_add_eq_zero,h]
  exact congrArg (P.leaf p (P.covariant i j p) (P.e r p) + ·)
    ((P.leaf_positive hp).symm _ _)

end Derivatives

section Norms

variable {W : Type*} [NormedAddCommGroup W]

/-- The norm `‖f(t)‖_{r,t}` on the slices. -/
def sliceNorm (r : ℝ≥0∞) (f : Point 3 → W) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => f (t,x)) r (P.μ t)

/-- The mixed norm `L^q_tL^r` over the times of a set J in `[0,S]`. -/
def mixedOn (J : Set ℝ) (q r : ℝ≥0∞) (f : Point 3 → W) : ℝ≥0∞ :=
  eLpNorm (P.sliceNorm r f) q (volume.restrict (J ∩ Icc 0 S))

/-- The mixed norm `L^q_tL^r` over `[0,S]`. -/
def mixed (q r : ℝ≥0∞) (f : Point 3 → W) : ℝ≥0∞ :=
  eLpNorm (P.sliceNorm r f) q (volume.restrict (Icc 0 S))

/-- The mixed norm over a set of times is at most the full norm. -/
theorem mixedOn_le (J : Set ℝ) (q r : ℝ≥0∞) (f : Point 3 → W) :
    P.mixedOn J q r f ≤ P.mixed q r f :=
  eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)

theorem volumeOn_eq (D : Set (Point 3)) :
    P.volumeOn D = (volume.withDensity fun p => ENNReal.ofReal (P.ρ p)).restrict D :=
  (restrict_withDensity' D _).symm

theorem volumeOn_mono {D D' : Set (Point 3)} (h : D ⊆ D') : P.volumeOn D ≤ P.volumeOn D' := by
  rw [volumeOn_eq,volumeOn_eq]
  exact Measure.restrict_mono h le_rfl

theorem volumeOn_restrict {D D' : Set (Point 3)} (h : D ⊆ D') :
    (P.volumeOn D').restrict D = P.volumeOn D := by
  rw [volumeOn_eq,volumeOn_eq,Measure.restrict_restrict_of_subset h]

theorem volumeOn_ac (D : Set (Point 3)) : P.volumeOn D ≪ volume.restrict D :=
  withDensity_absolutelyContinuous _ _

theorem volumeOn_null {D : Set (Point 3)} (h : volume D = 0) : P.volumeOn D = 0 :=
  Measure.measure_univ_eq_zero.mp (P.volumeOn_ac D (by
    rw [Measure.restrict_eq_zero.mpr h,Measure.coe_zero,Pi.zero_apply]))

theorem slab_measure (S : ℝ) : (volume.restrict (Icc 0 S)).prod (volume : Measure Space) =
    (volume : Measure (Point 3)).restrict (strip 0 S) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure Space)),Measure.prod_restrict]
  rfl

theorem density_ae : AEMeasurable P.ρ ((volume : Measure (Point 3)).restrict (strip 0 S)) :=
  P.density_smooth.continuousOn.aemeasurable (strip_measurable S)

theorem lintegral_slice {t : ℝ} (ht : t ∈ Icc 0 S) (F : Space → ℝ≥0∞) :
    ∫⁻ x, F x ∂P.μ t = ∫⁻ x, ENNReal.ofReal √(P.g (t,x)).det * F x := by
  have hc : Continuous fun x : Space => density (P.leaf (t,x)) := by
    refine ((smooth_det P.smooth_g).continuousOn.sqrt.comp_continuous
      (f := fun x : Space => ((t,x) : Point 3)) (by fun_prop) fun x => ⟨ht,mem_univ x⟩).congr ?_
    exact fun x => (P.leaf_density ⟨ht,mem_univ x⟩).symm
  rw [μ,leafVolume,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hc.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply,P.leaf_density ⟨ht,mem_univ x⟩]

/-- `dℳ = n dt dμ_t`. -/
theorem vol_slices {F : Point 3 → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (strip 0 S))) :
    ∫⁻ p, F p ∂P.vol = ∫⁻ t in Icc 0 S, ∫⁻ x, ENNReal.ofReal (P.n (t,x)) * F (t,x) ∂P.μ t := by
  have hd : AEMeasurable (fun p => ENNReal.ofReal (P.ρ p)) (volume.restrict (strip 0 S)) :=
    P.density_ae.ennreal_ofReal
  rw [vol,volumeOn,lintegral_withDensity_eq_lintegral_mul₀ hd hF,← slab_measure,
    lintegral_prod _ (by rw [slab_measure]; exact hd.mul hF)]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [P.lintegral_slice ht]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply,ρ,ENNReal.ofReal_mul (P.lapse_pos ⟨ht,mem_univ x⟩).le]
  ring

variable {f : Point 3 → W}

theorem measurable_on (hf : ContinuousOn f (strip 0 S)) {D : Set (Point 3)} (hs : D ⊆ strip 0 S) :
    AEStronglyMeasurable f (P.volumeOn D) :=
  ((hf.aestronglyMeasurable (strip_measurable S)).mono_measure
    (Measure.restrict_mono hs le_rfl)).mono_ac (P.volumeOn_ac D)

/-- The slice norms of a measurable field are measurable in time. -/
theorem sliceNorm_measurable (hf : AEStronglyMeasurable f (volume.restrict (strip 0 S)))
    {r : ℝ≥0∞} (h₀ : r ≠ 0) (hr : r ≠ ⊤) :
    AEMeasurable (P.sliceNorm r f) (volume.restrict (Icc 0 S)) := by
  have hg : AEMeasurable (fun p => ENNReal.ofReal √(P.g p).det) (volume.restrict (strip 0 S)) :=
    ((smooth_det P.smooth_g).continuousOn.sqrt.aemeasurable (strip_measurable S)).ennreal_ofReal
  have hF := hg.mul (hf.enorm.pow_const r.toReal)
  rw [← slab_measure] at hF
  refine (hF.lintegral_prod_right'.pow_const (1 / r.toReal)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [sliceNorm,eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ hr,P.lintegral_slice ht]
  rfl

end Norms

end Product

end Curvature.ProductSlab.FixedPhase

namespace Curvature.ProductSlab.Impulse.Slab

open FixedPhase (Product)
open Wave (Point)

variable {S Λ : ℝ} (G : Slab S Λ)

/-- The framed product of the slab of the impulse data. -/
def product : Product S where
  nonneg := G.lt.le
  le_one := G.le_one
  n := G.n
  g := G.g
  e := G.e
  u := G.u
  smooth_n := G.smooth_n
  smooth_g := G.smooth_g
  smooth_e := G.smooth_e
  smooth_u σ := ⟨fun _ => G.smooth_u σ,fun h => absurd h G.lt.ne'⟩
  lapse_pos hp := G.n_pos hp
  posDef hp := G.posDef hp
  orthonormal hp := G.orthonormal hp

theorem product_volume (D : Set (Point 3)) : G.product.volumeOn D = G.volumeOn D := rfl

theorem product_leaf (p : Point 3) : G.product.leaf p = G.leaf p := rfl

theorem product_covariant (i k : Fin 3) (p : Point 3) :
    G.product.covariant i k p = G.frameCovariant i k p := rfl

end Curvature.ProductSlab.Impulse.Slab
