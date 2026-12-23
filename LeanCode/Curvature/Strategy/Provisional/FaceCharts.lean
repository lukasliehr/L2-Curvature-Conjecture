import Curvature.Optical.Buffer.LabelMeasures
import Curvature.Optical.NormalizedPhase.SliceTransport
import Curvature.Strategy.Provisional.Broad

/-!
# Transported charts of the signed faces

For Definition `st:fd152-2:labels`. A full chart of one signed phase has the level as its first
label and moves its points with velocity `nN`. A diffeomorphism at time zero gives one by transport
with the flow. The section metric `γ` in the planar labels gives `dA_t = √det γ dy`, and the norm
`S(F)` is the `L²(dy)` norm of the pointwise time maximum along the rays.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (lapseExt lapseExt_measurable space)
open Optical.Slab (Germ)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The level and the two planar labels of a point of a slice. -/
abbrev FaceLabels := ℝ × EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ}

theorem slab_slice_smooth (T : TransportedDatum S) : Slab.Smooth (Icc 0 S) T.slab.slice := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  have h := T.slab.smooth_h (chartAt Space x) (chart_mem_maximalAtlas x) t ht x
    (mem_chart_source _ x)
  exact h.congr (.of_forall fun z => coefficients_self (T.slab.h z.1) x z.2)

theorem slab_lapse_smooth (T : TransportedDatum S) : Slab.Smooth (Icc 0 S) T.slab.n := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  exact T.slab.smooth_n (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)

/-- Full spatial charts of the signed phase `v_σ(·,·,ω)` at all times of `[0,S]`, jointly smooth up
to the caps with their inverses. The first label is the phase and `∂_t` lifts to `nL`. -/
structure FaceChart (T : TransportedDatum S) (σ : Sign) (θ : Sphere) where
  X : ℝ × FaceLabels → Space
  inverse : Event → FaceLabels
  slices : SliceDiffeo (Icc 0 S) inverse X
  level : ∀ t ∈ Icc 0 S, ∀ q : FaceLabels, T.v σ (t,X (t,q)) θ = q.1
  velocity : ∀ q : FaceLabels, ∀ t ∈ Icc 0 S,
    HasDerivWithinAt (fun s => X (s,q)) (rayVelocity T σ θ (t,X (t,q))) (Icc 0 S) t

namespace FaceChart

variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {F G : Event → Space}

/-- The chart transported by the flow from a diffeomorphism at time zero. -/
def ofInitial (h : UniformDatum T Λ) (hF : PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G)
    (e : FaceLabels ≃ₘ[ℝ] Space) (he : ∀ q, T.v σ (0,e q) θ = q.1) : FaceChart T σ θ where
  X p := F (p.1,e p.2)
  inverse p := e.symm (G p)
  slices := by
    refine ⟨fun z hz => ?_,fun z hz => ?_,fun t ht x => ?_,fun t ht q => ?_⟩
    · exact (hF.inverse_smooth z hz).postcomp hz isOpen_univ (mem_univ _)
        e.symm.contDiff.contDiffOn
    · have hc : Germ (Icc 0 S) (fun p : ℝ × FaceLabels => e p.2) z :=
        ⟨univ,_,isOpen_univ,mem_univ _,(e.contDiff.comp contDiff_snd).contDiffOn,.rfl⟩
      exact Slab.Germ.substitute (f := F) (a := fun p : ℝ × FaceLabels => e p.2)
        (hF.smooth (z.1,e z.2) ⟨hz.1,mem_univ _⟩) hc hz Subset.rfl
    · change F (t,e (e.symm (G (t,x)))) = x
      rw [e.apply_symm_apply,hF.right t ht]
    · change e.symm (G (t,F (t,e q))) = q
      rw [hF.left t ht,e.symm_apply_apply]
  level t ht q := (h.phase_constant hF ht _).trans (he q)
  velocity q t ht := hF.solution (e q) t ht

variable (C : FaceChart T σ θ) {t r : ℝ}

theorem smooth : Slab.Smooth (Icc 0 S) C.X := C.slices.inverse_smooth

/-- Every chart is the transport of its initial slice by the flow, `X_t = F_t ∘ X_0`. -/
theorem transport (hF : PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G) (ht : t ∈ Icc 0 S)
    (q : FaceLabels) : C.X (t,q) = F (t,C.X (0,q)) :=
  hF.unique _ (fun s => C.X (s,q)) rfl (C.velocity q) ht

theorem inverse_fst (ht : t ∈ Icc 0 S) (x : Space) : (C.inverse (t,x)).1 = T.v σ (t,x) θ :=
  (C.level t ht (C.inverse (t,x))).symm.trans
    (congrArg (fun x => T.v σ (t,x) θ) (C.slices.left t ht x))

/-- The curves at fixed labels are rays. -/
theorem ray (c : ℝ) (y : R₂) : IsRay T σ θ c fun t => C.X (t,(c,y)) :=
  ⟨C.level 0 (zero_time T) _,C.velocity _⟩

/-- Every ray of a face has a fixed label. -/
theorem exists_label (h : UniformDatum T Λ) {c : ℝ} {γ : ℝ → Space} (hγ : IsRay T σ θ c γ) :
    ∃ y : R₂, EqOn γ (fun t => C.X (t,(c,y))) (Icc 0 S) := by
  obtain ⟨F,G,hF⟩ := h.exists_flow σ θ
  have h0 := zero_time T
  have hq : ((c,(C.inverse (0,γ 0)).2) : FaceLabels) = C.inverse (0,γ 0) :=
    Prod.ext ((C.inverse_fst h0 _).trans hγ.initial).symm rfl
  refine ⟨(C.inverse (0,γ 0)).2,fun t ht => (UniformDatum.ray_flow hF hγ ht).trans ?_⟩
  change F (t,γ 0) = C.X (t,(c,(C.inverse (0,γ 0)).2))
  rw [hq,C.transport hF ht]
  exact congrArg (fun x => F (t,x)) (C.slices.left 0 h0 (γ 0)).symm

/-- The ray norm of a face is the supremum over the planar labels of any chart. -/
theorem rayNorm_eq (h : UniformDatum T Λ) (c : ℝ) (hr : r ≤ S) {k : ℕ} (H : SlotField k) :
    rayNorm T σ θ c r H = ⨆ y : R₂, eLpNorm (fun t => (T.phase σ).size (t,C.X (t,(c,y))) θ
      (H (t,C.X (t,(c,y))))) 2 (volume.restrict (Icc 0 r)) := by
  refine le_antisymm (iSup₂_le fun γ hγ => ?_) (iSup_le fun y => ?_)
  · obtain ⟨y,hy⟩ := C.exists_label h hγ
    refine le_iSup_of_le y (le_of_eq (eLpNorm_congr_ae ?_))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hy ⟨ht.1,ht.2.trans hr⟩]
  · exact le_iSup₂_of_le (fun t => C.X (t,(c,y))) (C.ray c y) le_rfl

/-! ### The metric in the labels -/

/-- The pull-back of `g_t` by the chart. -/
def metric (p : ℝ × FaceLabels) : FaceLabels →L[ℝ] FaceLabels →L[ℝ] ℝ :=
  (T.slab.slice (p.1,C.X p)).bilinearComp (spatialDeriv C.X p) (spatialDeriv C.X p)

theorem metric_apply (p : ℝ × FaceLabels) (v w : FaceLabels) : C.metric p v w =
    T.slab.slice (p.1,C.X p) (spatialDeriv C.X p v) (spatialDeriv C.X p w) := rfl

/-- The section metric `γ` in the planar labels. -/
def sectionMatrix (p : ℝ × FaceLabels) : Matrix (Fin 2) (Fin 2) ℝ :=
  Buffer.gram (C.metric p) (ContinuousLinearMap.inr ℝ ℝ R₂)

/-- The area density `√det γ`. -/
def density (p : ℝ × FaceLabels) : ℝ := √(C.sectionMatrix p).det

/-- The differential of the inverse is the inverse of the differential. -/
theorem inverse_deriv (ht : t ∈ Icc 0 S) (q w : FaceLabels) :
    fderiv ℝ (fun x => C.inverse (t,x)) (C.X (t,q)) (spatialDeriv C.X (t,q) w) = w := by
  have hX := ((C.smooth.spatial ht).differentiable (by simp) q).hasFDerivAt
  have hI := ((C.slices.smooth.spatial ht).differentiable (by simp) (C.X (t,q))).hasFDerivAt
  have hc := hI.comp q hX
  have he : (fun x => C.inverse (t,x)) ∘ (fun q => C.X (t,q)) = id :=
    funext (C.slices.right t ht)
  rw [he] at hc
  exact DFunLike.congr_fun (hc.unique (hasFDerivAt_id q)) w

theorem metric_symm (ht : t ∈ Icc 0 S) (q v w : FaceLabels) :
    C.metric (t,q) v w = C.metric (t,q) w v := (T.slab.riemannian t ht).symm _ _ _

theorem metric_pos (ht : t ∈ Icc 0 S) (q : FaceLabels) {w : FaceLabels} (hw : w ≠ 0) :
    0 < C.metric (t,q) w w := by
  refine (T.slab.riemannian t ht).positive _ _ fun h0 => hw ?_
  rw [← C.inverse_deriv ht q w]
  exact (congrArg _ h0).trans (map_zero _)

theorem sectionMatrix_pos (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    (C.sectionMatrix (t,q)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (.ext fun i k => C.metric_symm ht q _ _)) fun v hv => ?_
  rw [star_trivial]
  refine lt_of_lt_of_eq ?_ (Buffer.gram_quadratic (C.metric (t,q))
    (ContinuousLinearMap.inr ℝ ℝ R₂) (WithLp.toLp 2 v)).symm
  refine C.metric_pos ht q fun h => hv ?_
  exact congrArg WithLp.ofLp (congrArg Prod.snd h)

theorem density_pos (ht : t ∈ Icc 0 S) (q : FaceLabels) : 0 < C.density (t,q) :=
  Real.sqrt_pos.mpr (C.sectionMatrix_pos ht q).det_pos

theorem metric_smooth : Slab.Smooth (Icc 0 S) C.metric := fun z hz => by
  have hc := C.smooth z hz
  have hg : Germ (Icc 0 S) (fun p => T.slab.slice (p.1,C.X p)) z :=
    (slab_slice_smooth T (z.1,C.X z) ⟨hz.1,mem_univ _⟩).substitute hc hz Subset.rfl
  exact (Exterior.ScaledPhase.germ_pair hg hc.spatial).postcomp hz isOpen_univ (mem_univ _)
    Buffer.bilinearComp_smooth.contDiffOn

theorem density_smooth : Slab.Smooth (Icc 0 S) C.density := fun z hz =>
  Buffer.gram_germ _ (C.metric_smooth z hz) hz (C.sectionMatrix_pos hz.1 z.2).det_pos

/-! ### Area and bulk measure -/

/-- The slice of a chart as a diffeomorphism whose first label is the increasing phase `-v_σ`. -/
theorem increasing_slice (ht : t ∈ Icc 0 S) :
    ∃ e : FaceLabels ≃ₘ[ℝ] Space, ∀ z, e z = C.X (t,(-z.1,z.2)) := by
  obtain ⟨e₀,-,he⟩ := C.slices.slice ht
  let L : FaceLabels ≃L[ℝ] FaceLabels :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ R₂)
  exact ⟨L.toDiffeomorph.trans e₀.symm,fun z => he (L z)⟩

/-- The area of the section `{v_σ(t,·,ω) = c}` is `√det γ dy`. -/
theorem section_area (ht : t ∈ Icc 0 S) (c : ℝ) : faceArea T σ θ c t =
    (volume.withDensity fun y : R₂ => ENNReal.ofReal (C.density (t,(c,y)))).map
      fun y => C.X (t,(c,y)) := by
  obtain ⟨e,he⟩ := C.increasing_slice ht
  have hu (z : FaceLabels) : -T.v σ (t,e z) θ = z.1 := by
    rw [he,C.level t ht,neg_neg]
  rw [faceArea,PhaseSlab.sectionArea_eq (T.phase σ) ht (mem_univ θ),
    Buffer.level_area (PhaseSlab.regular (T.phase σ) ht (mem_univ θ)) e hu (-c)]
  have hY : (fun y : R₂ => e (-c,y)) = fun y => C.X (t,(c,y)) := funext fun y => by
    rw [he,neg_neg]
  have hd (y w : R₂) : fderiv ℝ (fun y : R₂ => e (-c,y)) y w =
      spatialDeriv C.X (t,(c,y)) (0,w) := by
    have h₁ := ((C.smooth.spatial ht).differentiable (by simp) (c,y)).hasFDerivAt
    have h₂ := h₁.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) c y)
    rw [hY]
    exact DFunLike.congr_fun h₂.fderiv w
  rw [hY]
  refine congrArg (fun J => (volume.withDensity J).map fun y : R₂ => C.X (t,(c,y))) ?_
  funext y
  refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √M.det) ?_
  ext i k
  rw [← hY,Buffer.areaMatrix_apply,hd,hd]
  exact congrArg (fun x => T.slab.slice (t,x) _ _) (congrFun hY y)

theorem lintegral_section (ht : t ∈ Icc 0 S) (c : ℝ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂faceArea T σ θ c t =
      ∫⁻ y : R₂, ENNReal.ofReal (C.density (t,(c,y))) * f (C.X (t,(c,y))) := by
  have hp : Measurable (Prod.mk c : R₂ → FaceLabels) := measurable_prodMk_left
  have hY := (C.smooth.spatial ht).continuous.measurable.comp hp
  have hJ := ((C.density_smooth.spatial ht).continuous.measurable.comp hp).ennreal_ofReal
  rw [C.section_area ht c]
  exact Buffer.lintegral_push hJ.aemeasurable hY.aemeasurable hf

/-- The chart `(t,y) ↦ (t,X_t(c,y))` of the face `{v_σ = c}`. -/
def face (c : ℝ) (p : ℝ × R₂) : Event := (p.1,C.X (p.1,(c,p.2)))

/-- The density `n√det γ` of the bulk measure against `dt dy`. -/
def bulkDensity (c : ℝ) (p : ℝ × R₂) : ℝ := T.slab.n (C.face c p) * C.density (p.1,(c,p.2))

theorem label_continuous (c : ℝ) :
    Continuous fun p : ℝ × R₂ => ((p.1,(c,p.2)) : ℝ × FaceLabels) := by
  fun_prop

theorem face_continuousOn (c : ℝ) : ContinuousOn (C.face c) (Icc 0 S ×ˢ univ) :=
  continuousOn_fst.prodMk (C.smooth.smooth.continuousOn.comp (label_continuous c).continuousOn
    fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem bulkDensity_continuousOn (c : ℝ) : ContinuousOn (C.bulkDensity c) (Icc 0 S ×ˢ univ) :=
  ((slab_lapse_smooth T).smooth.continuousOn.comp (C.face_continuousOn c)
    fun _ hp => ⟨hp.1,mem_univ _⟩).mul (C.density_smooth.smooth.continuousOn.comp
      (label_continuous c).continuousOn fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem bulkDensity_pos {p : ℝ × R₂} (hp : p.1 ∈ Icc 0 S) (c : ℝ) : 0 < C.bulkDensity c p :=
  mul_pos (T.slab.positive p.1 hp _) (C.density_pos hp _)

/-- Lebesgue measure in time over `[0,r]` and in the planar label. -/
def stripMeasure (r : ℝ) : Measure (ℝ × R₂) := (volume.restrict (Icc 0 r)).prod volume

theorem stripMeasure_eq (r : ℝ) : stripMeasure r = volume.restrict (Icc 0 r ×ˢ univ) := by
  rw [stripMeasure,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

theorem face_aemeasurable (hr : r ≤ S) (c : ℝ) : AEMeasurable (C.face c) (stripMeasure r) ∧
    AEMeasurable (fun p => ENNReal.ofReal (C.bulkDensity c p)) (stripMeasure r) := by
  have hm : MeasurableSet (Icc 0 r ×ˢ univ : Set (ℝ × R₂)) := measurableSet_Icc.prod .univ
  have hs : (Icc 0 r ×ˢ univ : Set (ℝ × R₂)) ⊆ Icc 0 S ×ˢ univ :=
    prod_mono_left (Icc_subset_Icc_right hr)
  rw [stripMeasure_eq]
  exact ⟨((C.face_continuousOn c).mono hs).aemeasurable hm,
    (((C.bulkDensity_continuousOn c).mono hs).aemeasurable hm).ennreal_ofReal⟩

/-- The bulk measure `n dt dA_t` of the face in a chart is `n√det γ dt dy`. -/
theorem faceMeasure_map (hr : r ≤ S) (c : ℝ) : faceMeasure T σ θ c r =
    ((stripMeasure r).withDensity fun p => ENNReal.ofReal (C.bulkDensity c p)).map (C.face c) := by
  obtain ⟨hF,hJ⟩ := C.face_aemeasurable hr c
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_faceMeasure T σ θ c hr hf,Buffer.lintegral_push hJ hF hf]
  refine Eq.trans ?_ (lintegral_prod _ (hJ.mul (hf.comp_aemeasurable hF))).symm
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have ht' : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hr⟩
  have he (x : Space) : ENNReal.ofReal (T.slab.n (t,x)) = lapseExt T.slab (t,x) :=
    congrArg ENNReal.ofReal (indicator_of_mem
      (show (t,x) ∈ space (Time.Domain.closedInterval T.pos) Space from ⟨ht',mem_univ _⟩) _).symm
  have hm : Measurable fun x => ENNReal.ofReal (T.slab.n (t,x)) * f (t,x) := by
    simp only [he]
    exact ((lapseExt_measurable T.slab).mul hf).comp measurable_prodMk_left
  refine (C.lintegral_section ht' c hm).trans (lintegral_congr fun y => ?_)
  change _ = ENNReal.ofReal (T.slab.n (t,C.X (t,(c,y))) * C.density (t,(c,y))) * f (t,_)
  rw [ENNReal.ofReal_mul (T.slab.positive t ht' _).le,mul_left_comm,mul_assoc]

/-! ### Time maxima -/

/-- The pointwise maximum over `[0,r]` of a magnitude along the ray with the planar label y. -/
def rayMax (c r : ℝ) (m : Event → ℝ) (y : R₂) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 r, ENNReal.ofReal |m (C.face c (t,y))|

/-- The norm `S(F)` on a face, the `L²(dy)` norm of the pointwise time maximum of the magnitude of
a field. The magnitude is any function on the face, for example the screen length of a screen
tensor. -/
def maxNorm (c r : ℝ) (m : Event → ℝ) : ℝ≥0∞ := eLpNorm (C.rayMax c r m) 2 volume

theorem maxNorm_mono (c : ℝ) {r r' : ℝ} (h : r ≤ r') (m : Event → ℝ) :
    C.maxNorm c r m ≤ C.maxNorm c r' m :=
  eLpNorm_mono_enorm fun _ => biSup_mono (Icc_subset_Icc_right h)

/-- For a magnitude continuous on the face the time maximum is attained. -/
theorem rayMax_attained (c : ℝ) (h0 : 0 ≤ r) {m : Event → ℝ}
    (hm : ContinuousOn (fun p => m (C.face c p)) (Icc 0 r ×ˢ univ)) (y : R₂) :
    ∃ t ∈ Icc 0 r, C.rayMax c r m y = ENNReal.ofReal |m (C.face c (t,y))| ∧
      ∀ s ∈ Icc 0 r, |m (C.face c (s,y))| ≤ |m (C.face c (t,y))| := by
  have hc : ContinuousOn (fun t => |m (C.face c (t,y))|) (Icc 0 r) :=
    (hm.comp (Continuous.prodMk_left y).continuousOn fun _ ht => ⟨ht,mem_univ _⟩).abs
  obtain ⟨t,ht,hx⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr h0⟩ hc
  exact ⟨t,ht,le_antisymm (iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal (hx hs))
    (le_iSup₂_of_le t ht le_rfl),fun s hs => hx hs⟩

end FaceChart

end Curvature.Strategy.Provisional
