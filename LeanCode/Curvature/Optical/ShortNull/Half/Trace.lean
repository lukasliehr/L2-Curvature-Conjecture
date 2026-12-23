import Curvature.Atoms.WeakRegular.Initial
import Curvature.Atoms.WeakRegular.Trace
import Curvature.Measure.Transport
import Curvature.Optical.ShortNull.Surface.Space

/-!
# The intrinsic half trace in a global chart

For the traces of `st:fd149-2:predicates`: on a Riemannian surface with a global comparable chart
the closed form of the trivial complex line with the connection `d` is the closed form of the plane
with the pulled back metric. Compact smooth tests correspond under the chart, with the same mass and
energy, so the two completions, resolvents and fourth roots agree. The trace of a real function in
`Atoms.Scalar.Trace` therefore exists if and only if its half norm in the chart is finite, and then
it is this norm.
-/

open Filter MeasureTheory Bundle Module Set
open scoped ENNReal Bundle ContDiff InnerProductSpace Manifold Topology
noncomputable section

namespace Curvature.Atoms.Scalar

open Heat Hermitian
open Heat.Plane (Comparable X)
open Heat.PlaneScalar (Test V₀)
open Optical.ShortNull (half rangeSize FormIso complexify)
open Sobolev (axis)

attribute [local instance] InnerProductSpace.complexToReal

local notation "E" => Bel.Boundary.Plane
local notation "I" => 𝓘(ℝ,E)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

section Algebra

variable {V ι κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {k : LinearMap.BilinForm ℝ V}

/-- The trace of a complex-valued bilinear map in an orthonormal and in an arbitrary basis. -/
theorem complex_trace {b : Basis ι ℝ V} (hb : Observer.OrthoFrame k b) (c : Basis κ ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) : ∑ i, B (b i) (b i) =
      ∑ i, ∑ j, ((LinearMap.BilinForm.toMatrix c k)⁻¹ i j : ℂ) * B (c i) (c j) := by
  have hr := FaceTrace.matrix_formula hb c (B.compr₂ Complex.reLm)
  have hi := FaceTrace.matrix_formula hb c (B.compr₂ Complex.imLm)
  simp only [LinearMap.compr₂_apply,Complex.reLm_coe,Complex.imLm_coe] at hr hi
  refine Complex.ext ?_ ?_
  · simp only [Complex.re_sum,Complex.re_ofReal_mul]
    exact hr
  · simp only [Complex.im_sum,Complex.im_ofReal_mul]
    exact hi

/-- An almost everywhere identity in measure preserving coordinates. -/
theorem ae_transfer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α}
    {ν' : Measure β} {φ : α → β} {ψ : β → α} (hφ : MeasurePreserving φ ν ν')
    (hψ : MeasurePreserving ψ ν' ν) (h : ∀ x, φ (ψ x) = x) {F : α → ℂ} {v w : β → ℂ}
    (hF : F =ᵐ[ν] v ∘ φ) : v =ᵐ[ν'] w ↔ F =ᵐ[ν] w ∘ φ := by
  refine ⟨fun hv => hF.trans (hφ.quasiMeasurePreserving.ae_eq_comp hv),fun hw => ?_⟩
  filter_upwards [hψ.quasiMeasurePreserving.ae_eq_comp (hF.symm.trans hw)] with x hx
  have h₁ : v (φ (ψ x)) = w (φ (ψ x)) := hx
  rwa [h] at h₁

section Range

open Optical.ShortNull (rangeSize_apply rangeSize_finite)

variable {H V H' V' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] {F : ClosedForm H V} {F' : ClosedForm H' V'} (U : FormIso F F')

/-- The fourth-root range with its norm under an isometry of forms. -/
theorem half_transfer {x : H'} {r : ℝ} : (∃ u : F.Half, ‖u‖ = r ∧ U.pivot (F.halfInclusion u) = x) ↔
    0 ≤ r ∧ rangeSize F' x = ENNReal.ofReal r := by
  constructor
  · rintro ⟨u,rfl,rfl⟩
    have h : U.pivot (F.halfInclusion u) = F'.quarter (U.pivot u.preimage) := U.quarter u.preimage
    refine ⟨norm_nonneg _,?_⟩
    rw [h,rangeSize_apply,← ofReal_norm,U.pivot.norm_map]
    rfl
  · rintro ⟨hr,h⟩
    obtain ⟨y,rfl⟩ := (rangeSize_finite F').mp (h.trans_lt ENNReal.ofReal_lt_top)
    rw [rangeSize_apply,← ofReal_norm,
      ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hr] at h
    refine ⟨⟨U.pivot.symm y⟩,(U.pivot.symm.norm_map y).trans h,?_⟩
    exact (U.quarter (U.pivot.symm y)).trans (congrArg F'.quarter (U.pivot.apply_symm_apply y))

/-- The half norm in the plane through an isometry of forms. -/
theorem half_plane {c : ℝ} {P : Comparable c} (W : FormIso F (Optical.ShortNull.form P))
    (f : X → ℝ) {r : ℝ} : (∃ u : F.Half, ‖u‖ = r ∧
      ⇑(W.pivot (F.halfInclusion u)) =ᵐ[P.μ] complexify f) ↔
        0 ≤ r ∧ half P f = ENNReal.ofReal r := by
  by_cases hm : MemLp (complexify f) 2 P.μ
  · rw [Optical.ShortNull.half_of_memLp P hm,← half_transfer W]
    refine exists_congr fun u => and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
    · exact Lp.ext (h.trans hm.coeFn_toLp.symm)
    · rw [h]
      exact hm.coeFn_toLp
  · rw [half,dif_neg hm]
    refine ⟨fun ⟨u,_,hu⟩ => (hm ((memLp_congr_ae hu).mp (Lp.memLp _))).elim,fun h => ?_⟩
    exact (ENNReal.ofReal_ne_top h.2.symm).elim

end Range

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField 𝓘(ℝ,Bel.Boundary.Plane) M} (hg : IsRiemannian 𝓘(ℝ,Bel.Boundary.Plane) g)

local notation "C" => SmoothAction.coordinates (action M)
local notation "μ" => hg.toSmoothMetric.volumeMeasure e
local notation "G" => volumeGraph hg (connection M) (smooth M) (action M) (complex M) C e

/-- A global chart of a surface in which the metric is comparable to the Euclidean one. -/
structure PlaneChart (g : BilinearField 𝓘(ℝ,Bel.Boundary.Plane) M) (c : ℝ) where
  plane : Comparable c
  map : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Bel.Boundary.Plane) X M ∞
  isometry : ∀ x u v, plane.g x u v = g (map x) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Bel.Boundary.Plane) map x u)
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Bel.Boundary.Plane) map x v)

/-- The representative of a class as a complex function. -/
def value (q : (C).Space μ) : M → ℂ := (C).representative q

omit [T2Space M] in
theorem value_mem (q : (C).Space μ) : Measurable (value hg q) ∧ MemLp (value hg q) 2 μ :=
  (mem_iff μ (value hg q)).mp ((C).mem_representative q)

omit [T2Space M] in
theorem value_eq {q : (C).Space μ} {f : M → ℂ} (hf : Hilbert.Sections.MemL2 ℂ μ
    (show ∀ x, Line M x from f)) (h : (C).classOf hf = q) : f =ᵐ[μ] value hg q :=
  ((C).represents_iff q hf).mp h

omit [T2Space M] in
theorem value_add (p q : (C).Space μ) : value hg (p+q) =ᵐ[μ] value hg p + value hg q := by
  refine (value_eq hg ((C).frame.mem_add ((C).mem_representative p)
    ((C).mem_representative q)) ?_).symm
  exact ((C).classOf_add _ _).trans
    (congrArg₂ (· + ·) ((C).classOf_representative p) ((C).classOf_representative q))

omit [T2Space M] in
theorem value_smul (a : ℂ) (q : (C).Space μ) : value hg (a • q) =ᵐ[μ] a • value hg q := by
  refine (value_eq hg ((C).mem_smul a ((C).mem_representative q)) ?_).symm
  exact ((C).classOf_smul a _).trans (congrArg (a • ·) ((C).classOf_representative q))

namespace PlaneChart

variable {c : ℝ} (S : PlaneChart g c)

omit [IsManifold 𝓘(ℝ,Bel.Boundary.Plane) ∞ M] [T2Space M] [SecondCountableTopology M] in
theorem embedding : MeasurableEmbedding S.map :=
  S.map.toHomeomorph.measurableEmbedding

omit [T2Space M] in
theorem preserving : MeasurePreserving S.map S.plane.μ μ := by
  have h := Transport.metric_volume S.map S.plane.riemannian.toSmoothMetric hg.toSmoothMetric
    (funext fun x => by
      ext u v
      exact (S.isometry x u v).symm) (EuclideanSpace.basisFun (Fin 2) ℝ)
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  rwa [S.plane.volume_eq] at h

omit [T2Space M] in
theorem preserving_symm : MeasurePreserving S.map.symm μ S.plane.μ :=
  (S.preserving hg).symm S.map.toHomeomorph.toMeasurableEquiv

/-- Classes on the surface in the coordinates of the chart. -/
def pivot : (C).Space μ ≃ₗᵢ[ℂ] Lp ℂ 2 S.plane.μ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun q => ((value_mem hg q).2.comp_measurePreserving (S.preserving hg)).toLp _
      map_add' := fun p q => by
        apply Lp.ext
        have h := (S.preserving hg).quasiMeasurePreserving.ae_eq_comp (value_add hg p q)
        filter_upwards [((value_mem hg (p+q)).2.comp_measurePreserving
            (S.preserving hg)).coeFn_toLp,
          ((value_mem hg p).2.comp_measurePreserving (S.preserving hg)).coeFn_toLp,
          ((value_mem hg q).2.comp_measurePreserving (S.preserving hg)).coeFn_toLp,
          Lp.coeFn_add (((value_mem hg p).2.comp_measurePreserving (S.preserving hg)).toLp _)
            (((value_mem hg q).2.comp_measurePreserving (S.preserving hg)).toLp _),h]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₄,Pi.add_apply,h₂,h₃]
        exact h₅
      map_smul' := fun a q => by
        apply Lp.ext
        have h := (S.preserving hg).quasiMeasurePreserving.ae_eq_comp (value_smul hg a q)
        filter_upwards [((value_mem hg (a • q)).2.comp_measurePreserving
            (S.preserving hg)).coeFn_toLp,
          ((value_mem hg q).2.comp_measurePreserving (S.preserving hg)).coeFn_toLp,
          Lp.coeFn_smul a (((value_mem hg q).2.comp_measurePreserving (S.preserving hg)).toLp _),h]
          with x h₁ h₂ h₃ h₄
        rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂]
        exact h₄
      norm_map' := fun q => by
        change ‖((value_mem hg q).2.comp_measurePreserving (S.preserving hg)).toLp _‖ = ‖q‖
        rw [Lp.norm_toLp,eLpNorm_comp_measurePreserving (value_mem hg q).2.aestronglyMeasurable
          (S.preserving hg)]
        conv_rhs => rw [← (C).classOf_representative q,(C).classOf_norm]
        rw [eLpNorm_norm]
        rfl } fun u => by
      let w := (Lp.aestronglyMeasurable u).mk u
      have hw : w =ᵐ[S.plane.μ] u := (Lp.aestronglyMeasurable u).ae_eq_mk.symm
      have hm : Measurable w := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
      have hf : Hilbert.Sections.MemL2 ℂ μ (show ∀ x, Line M x from w ∘ S.map.symm) :=
        (mem_iff μ (w ∘ S.map.symm)).mpr ⟨hm.comp S.map.symm.continuous.measurable,
          ((memLp_congr_ae hw).mpr (Lp.memLp u)).comp_measurePreserving (S.preserving_symm hg)⟩
      refine ⟨(C).classOf hf,Lp.ext ?_⟩
      have h := (S.preserving hg).quasiMeasurePreserving.ae_eq_comp (value_eq hg hf rfl)
      refine (((value_mem hg ((C).classOf hf)).2.comp_measurePreserving
        (S.preserving hg)).coeFn_toLp).trans (h.symm.trans (EventuallyEq.trans ?_ hw))
      exact .of_forall fun x => congrArg w (S.map.symm_apply_apply x)

omit [T2Space M] in
theorem pivot_ae (q : (C).Space μ) :
    ⇑(S.pivot hg q) =ᵐ[S.plane.μ] value hg q ∘ S.map :=
  ((value_mem hg q).2.comp_measurePreserving (S.preserving hg)).coeFn_toLp

/-- Compact smooth tests in the coordinates of the chart. -/
def pullTest : (action M).tests ≃ₗ[ℂ] Test where
  toFun f :=
    have h := (tests_iff (show M → ℂ from f.val)).mp f.property
    ⟨(show M → ℂ from f.val) ∘ S.map,contMDiff_iff_contDiff.mp (h.1.comp S.map.contMDiff),
      h.2.comp_homeomorph S.map.toHomeomorph,Set.subset_univ _⟩
  invFun f := ⟨(show ∀ x, Line M x from f ∘ S.map.symm),(tests_iff (f ∘ S.map.symm)).mpr
    ⟨(contMDiff_iff_contDiff.mpr f.contDiff).comp S.map.symm.contMDiff,
      f.hasCompactSupport.comp_homeomorph S.map.symm.toHomeomorph⟩⟩
  left_inv f := Subtype.ext (funext fun x =>
    congrArg (show M → ℂ from f.val) (S.map.apply_symm_apply x))
  right_inv f := by ext x; exact congrArg f (S.map.symm_apply_apply x)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

omit [IsManifold 𝓘(ℝ,Bel.Boundary.Plane) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] in
theorem pullTest_apply (f : (action M).tests) (x : X) :
    S.pullTest f x = (show M → ℂ from f.val) (S.map x) := rfl

/-- The coordinate vectors of the chart at a point. -/
def coordinateBasis (x : X) : Basis (Fin 2) ℝ (TangentSpace I (S.map x)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (S.map.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

omit [IsManifold 𝓘(ℝ,Bel.Boundary.Plane) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
theorem coordinateBasis_apply (x : X) (i : Fin 2) : S.coordinateBasis x i =
    mfderiv 𝓘(ℝ,X) I S.map x (axis i) := by
  rw [coordinateBasis,Basis.map_apply]
  exact congrArg (mfderiv 𝓘(ℝ,X) I S.map x) (by simp [axis])

omit [MeasurableSpace M] [BorelSpace M] in
/-- The energy density of a test in the coordinates of the chart. -/
theorem energy_density (f : (action M).tests) (x : X) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
    formPair (tangentFrame hg) (connection M f.val) (connection M f.val) (S.map x) =
      S.plane.formPair x (fun i => fderiv ℝ (S.pullTest f) x (axis i))
        (fun i => fderiv ℝ (S.pullTest f) x (axis i)) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  let h : M → ℂ := f.val
  have hs : ContMDiff I 𝓘(ℝ,ℂ) ∞ h := ((tests_iff h).mp f.property).1
  let l : TangentSpace I (S.map x) →L[ℝ] ℂ := mvfderiv I h (S.map x)
  have hd (i : Fin 2) : fderiv ℝ (S.pullTest f) x (axis i) = l (S.coordinateBasis x i) := by
    rw [S.coordinateBasis_apply]
    have h₁ : mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℂ) (h ∘ S.map) x =
        (mfderiv I 𝓘(ℝ,ℂ) h (S.map x)).comp (mfderiv 𝓘(ℝ,X) I S.map x) :=
      mfderiv_comp x (hs.mdifferentiable (by simp) _)
        (S.map.contMDiff.mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv] at h₁
    exact DFunLike.congr_fun h₁ (axis i)
  let B : TangentSpace I (S.map x) →ₗ[ℝ] TangentSpace I (S.map x) →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun v w => inner ℂ (l w) (l v))
      (fun v v' w => by rw [map_add,inner_add_right])
      (fun a v w => by rw [map_smul,inner_smul_right_eq_smul])
      (fun v w w' => by rw [map_add,inner_add_left])
      (fun a v w => by rw [map_smul,inner_smul_left_eq_smul])
  have ht := complex_trace (tangent_ortho hg (S.map x)) (S.coordinateBasis x) B
  have hm : LinearMap.BilinForm.toMatrix (S.coordinateBasis x) (g (S.map x)).toBilinForm =
      S.plane.matrix x := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,S.coordinateBasis_apply,S.coordinateBasis_apply]
    exact (S.isometry x (axis i) (axis j)).symm
  rw [hm] at ht
  simp only [hd]
  exact ht

/-- The mass and the energy of compact tests agree. -/
theorem test_norm (f : (action M).tests) :
    ‖PlaneScalar.lift S.plane (S.pullTest f)‖ = ‖(G).lift f‖ := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
  have h₁ := PlaneScalar.test_inner S.plane (S.pullTest f) (S.pullTest f)
  have h₂ := (G).inner_eq_add ((G).lift f) ((G).lift f)
  have h₃ := test_energy hg (connection M) (smooth M) (compatible M) (action M) (complex M) C e f f
  rw [closedForm,TestGraph.form_q] at h₃
  have h₄ := ((C).classOf_pairing ((action M).test_mem μ f) ((action M).test_mem μ f)).2.1
  have h₅ : (∫ x, inner ℂ ((show M → ℂ from f.val) x) ((show M → ℂ from f.val) x) ∂μ) =
      ∫ x, inner ℂ (S.pullTest f x) (S.pullTest f x) ∂S.plane.μ :=
    ((S.preserving hg).integral_comp S.embedding
      fun x => inner ℂ ((show M → ℂ from f.val) x) ((show M → ℂ from f.val) x)).symm
  have h₆ : (∫ x, formPair (tangentFrame hg) (connection M f.val) (connection M f.val) x ∂μ) =
      ∫ x, S.plane.formPair x (fun i => fderiv ℝ (S.pullTest f) x (axis i))
        (fun i => fderiv ℝ (S.pullTest f) x (axis i)) ∂S.plane.μ :=
    ((S.preserving hg).integral_comp S.embedding _).symm.trans
      (integral_congr_ae (.of_forall fun x => S.energy_density hg f x))
  have h₇ : (inner ℂ ((G).lift f) ((G).lift f) : ℂ) =
      inner ℂ (PlaneScalar.lift S.plane (S.pullTest f)) (PlaneScalar.lift S.plane (S.pullTest f)) :=
    h₂.trans ((congrArg₂ (· + ·) (Eq.trans h₄ h₅) (h₃.trans h₆)).trans h₁.symm)
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h₇
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h₇)).symm

/-- The correspondence of the completed form domains. -/
def domain : (G).Domain ≃ₗᵢ[ℂ] V₀ S.plane :=
  haveI := (PlaneScalar.completion S.plane).2.2.1
  have h := completion hg (connection M) (smooth M) (action M) (complex M) C e
  haveI := h.2.2.1
  S.pullTest.extendOfIsometry (G).lift (PlaneScalar.lift S.plane) h.2.1
    (PlaneScalar.completion S.plane).2.1 (S.test_norm hg)

theorem domain_lift (f : (action M).tests) :
    S.domain hg ((G).lift f) = PlaneScalar.lift S.plane (S.pullTest f) :=
  haveI := (PlaneScalar.completion S.plane).2.2.1
  have h := completion hg (connection M) (smooth M) (action M) (complex M) C e
  haveI := h.2.2.1
  LinearEquiv.extendOfIsometry_eq S.pullTest (G).lift (PlaneScalar.lift S.plane) h.2.1
    (PlaneScalar.completion S.plane).2.1 (S.test_norm hg) f

/-- The closed form of the line on the surface is the closed form of the plane. -/
def formIso : FormIso (scalarForm hg) (Optical.ShortNull.form S.plane) where
  pivot := S.pivot hg
  domain := S.domain hg
  commutes v := (completion hg (connection M) (smooth M) (action M) (complex M) C
      e).2.1.induction_on v (isClosed_eq
        ((S.pivot hg).continuous.comp (scalarForm hg).iota.continuous)
      ((Optical.ShortNull.form S.plane).iota.continuous.comp (S.domain hg).continuous)) fun f => by
    letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
    rw [S.domain_lift hg]
    apply Lp.ext
    have h := (S.preserving hg).quasiMeasurePreserving.ae_eq_comp
      (value_eq hg ((action M).test_mem μ f) rfl)
    exact (S.pivot_ae hg _).trans (h.symm.trans
      (Optical.ShortNull.form_lift S.plane (S.pullTest f)).symm)

omit [T2Space M] in
/-- A class on the surface is represented by a real function if and only if its image is. -/
theorem represents_iff (q : (C).Space μ) (f : M → ℝ) : value hg q =ᵐ[μ] (fun x => (f x : ℂ)) ↔
    ⇑(S.pivot hg q) =ᵐ[S.plane.μ] complexify (f ∘ S.map) := by
  rw [Optical.ShortNull.complexify_real]
  exact ae_transfer (S.preserving hg) (S.preserving_symm hg) S.map.apply_symm_apply
    (S.pivot_ae hg q)

theorem trace_pivot (f : M → ℝ) (r : ℝ) : Trace hg f r ↔ ∃ u : (scalarForm hg).Half, ‖u‖ = r ∧
    ⇑(S.pivot hg ((scalarForm hg).halfInclusion u)) =ᵐ[S.plane.μ] complexify (f ∘ S.map) :=
  exists_congr fun u => and_congr_right fun _ =>
    S.represents_iff hg ((scalarForm hg).halfInclusion u) f

/-- The trace of a real function on the surface is its half norm in the chart. -/
theorem trace_iff (f : M → ℝ) {r : ℝ} :
    Trace hg f r ↔ 0 ≤ r ∧ half S.plane (f ∘ S.map) = ENNReal.ofReal r :=
  (S.trace_pivot hg f r).trans (half_plane (S.formIso hg) (f ∘ S.map))

/-- A function of finite half norm in the chart has a trace, and its size is this norm. -/
theorem exists_trace {f : M → ℝ} (h : half S.plane (f ∘ S.map) < ⊤) :
    ∃ r : ℝ, Trace hg f r ∧ ENNReal.ofReal r = half S.plane (f ∘ S.map) :=
  ⟨_,(S.trace_iff hg f).mpr ⟨ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal h.ne).symm⟩,
    ENNReal.ofReal_toReal h.ne⟩

end PlaneChart
end Curvature.Atoms.Scalar
