import Curvature.Connection.Setting.Scalar
import Curvature.Optical.HessianProjection.Family
import Curvature.Optical.HessianProjection.Sections

/-!
# The frame derivatives of an optical phase

Lemma `st:A-exact:frame`. The two symmetric Hessians, of the clock and of the phase, and the unit
lengths of the frame are the laws of the jet of a phase, and all rows follow from them by testing
with the frame and with screen vectors. The identities are stated at every point of the closed slab
and for every tangent vector, which includes the caps. The slice connection `∇` acts on the
restrictions of spatial fields to the slices, which are smooth fields there.
-/

open Bundle Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

section Restriction

open InducedConnection (chart project project_pair projection projection_pair)

variable {E F H K P N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  [TopologicalSpace N] [ChartedSpace H P] [ChartedSpace K N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold I ∞ P] [IsManifold J ∞ N] {h : BilinearField J N} {j : P → N} [I.Boundaryless]

/-- The tangential part of a smooth ambient field along a submanifold is a smooth field. -/
theorem projected_field (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h)
    (hj : ContMDiff I J ∞ j) {Z : ∀ q : N, TangentSpace J q} (hZ : SmoothField J Z) :
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (projection hg x (Z (j x)))) := fun p => by
  letI := FiniteDimensional.complete ℝ E
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨V,B⟩ := hh.representative_spec (j p)
  obtain ⟨G,W,C⟩ := hZ (j p) (j p) (mem_extChartAt_source _)
  obtain ⟨f,D,V',R,-,Q⟩ := chart hg hh hj p
  have hf : f (extChartAt I p p) = extChartAt J (j p) (j p) := R.agrees _ hp R.mem
  have hO : IsOpen (U ∩ (D ∩ f ⁻¹' (V ∩ W))) := A.metric.isOpen.inter
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen (B.metric.isOpen.inter C.isOpen))
  have hm : extChartAt I p p ∈ U ∩ (D ∩ f ⁻¹' (V ∩ W)) :=
    ⟨A.mem,R.mem,by rw [mem_preimage,hf]; exact ⟨B.mem,C.mem⟩⟩
  have hs : ContDiffOn ℝ ∞ (fun y => project (fderiv ℝ f y) (hg.representative p y)
      (hh.representative (j p) (f y)) (G (f y))) (U ∩ (D ∩ f ⁻¹' (V ∩ W))) :=
    (Q.smooth_project.mono fun _ hy => hy.2.1).clm_apply
      (C.smooth.comp (R.smooth.mono fun _ hy => hy.2.1) fun _ hy => hy.2.2.2)
  have hc : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I p) p := contMDiffAt_extChartAt
  have hv : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ (fun y => (⟨y,project (fderiv ℝ f y)
      (hg.representative p y) (hh.representative (j p) (f y)) (G (f y))⟩ :
        TangentBundle 𝓘(ℝ,E) E)) (extChartAt I p p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hs.contDiffAt (hO.mem_nhds hm))
  refine (hv.mpullback_vectorField_preimage hc (chartD_invertible I hp)
    (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    hc.continuousAt.preimage_mem_nhds (hO.mem_nhds hm)] with q hq hU
  have hjq := (hj q).mdifferentiableAt (by simp)
  have he : project (fderiv ℝ f (extChartAt I p q)) (hg.representative p (extChartAt I p q))
      (hh.representative (j p) (f (extChartAt I p q))) (G (f (extChartAt I p q))) =
        chartD I p q (projection hg q (Z (j q))) := by
    refine (A.metric.invertible _ hU.1).injective (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨v,rfl⟩ := (chartD_invertible I hq).surjective v
    have h₁ := hU.2.2
    rw [mem_preimage,R.agrees _ hq hU.2.1] at h₁
    rw [project_pair (A.metric.invertible _ hU.1),A.eval hq hU.1,projection_pair,
      R.deriv hq hU.2.1 hjq,R.agrees _ hq hU.2.1,C.eval (R.mapsTo _ hq hU.2.1) h₁.2,
      B.eval (R.mapsTo _ hq hU.2.1) h₁.1]
  have h₂ : (chartD I p q).inverse (project (fderiv ℝ f (extChartAt I p q))
      (hg.representative p (extChartAt I p q)) (hh.representative (j p) (f (extChartAt I p q)))
        (G (f (extChartAt I p q)))) = projection hg q (Z (j q)) := by
    rw [he]
    exact (chartD_invertible I hq).inverse_apply_self _
  exact congrArg (TotalSpace.mk' E q) h₂.symm

end Restriction

section Rows

open AngularGeometry (Jet)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : Jet E} (h : j.Laws)
include h

/-- `D_XT = -k(X,·)^♯`. -/
theorem row_time (X : E) : j.DT X = -j.sharp (j.k X) := by
  refine h.ext fun Z => ?_
  rw [map_neg,neg_apply,h.sharp_pair,Jet.k_apply,neg_neg]

/-- `kN = κ + δN` as vectors. -/
theorem row_second : j.sharp (j.k j.N) = j.sharp j.kappa + j.delta • j.N := by
  refine h.ext_screen ?_ ?_ fun Z => ?_
  · rw [h.sharp_pair,map_add,add_apply,h.sharp_pair,map_smul,smul_apply,← h.kappa_proj,
      h.proj_T,map_zero,h.NT,smul_zero,add_zero,h.k_T]
  · rw [h.sharp_pair,map_add,add_apply,h.sharp_pair,map_smul,smul_apply,← h.kappa_proj,
      h.proj_N,map_zero,h.NN,zero_add,smul_eq_mul,mul_one]
    rfl
  · rw [h.sharp_pair,map_add,add_apply,h.sharp_pair,map_smul,smul_apply,h.kappa_proj,
      h.N_pair,smul_zero,add_zero]
    rfl

/-- `∇_NN = κ - ζ^♯`, the derivative of `N = L - T` along itself without its part along `T`. -/
theorem row_alpha : j.DL j.N - j.DT j.N + j.delta • j.T = j.sharp j.kappa - j.sharp j.zeta := by
  rw [h.along_N,row_time h,row_second h,Jet.L]
  module

/-- `∇_{ΠX}N = ΘX`. -/
theorem row_normal (X : E) : j.DL (j.proj X) - j.DT (j.proj X) +
    j.g (j.DL (j.proj X) - j.DT (j.proj X)) j.T • j.T = j.sharp (j.theta X) := by
  have hT : j.g (j.DL (j.proj X) - j.DT (j.proj X)) j.N = 0 := by
    have h₁ := h.DL_L (j.proj X)
    rw [Jet.L,map_add,h.DL_T,Jet.k_apply] at h₁
    rw [map_sub,sub_apply]
    linarith
  refine h.ext_screen ?_ ?_ fun Z => ?_
  · rw [map_add,add_apply,map_smul,smul_apply,h.TT,h.sharp_pair,smul_eq_mul,mul_neg_one,
      add_neg_cancel,Jet.theta,add_apply,add_apply,← h.chi_proj_right,← h.eta_proj_right,h.proj_T,
      map_zero,map_zero,add_zero]
  · rw [map_add,add_apply,map_smul,smul_apply,h.TN,hT,h.sharp_pair,smul_zero,
      add_zero,Jet.theta,add_apply,add_apply,← h.chi_proj_right,← h.eta_proj_right,h.proj_N,
      map_zero,map_zero,add_zero]
  · rw [map_add,add_apply,map_smul,smul_apply,h.T_pair,smul_zero,add_zero,h.sharp_pair,
      Jet.theta,add_apply,add_apply,h.chi_proj_right,h.eta_proj_right,Jet.chi_apply,Jet.eta_apply,
      Jet.k_apply,map_sub,sub_apply,sub_eq_add_neg]

/-- `κ - ζ^♯` is minus the projected gradient of `log b`. -/
theorem row_log {G : E} (hG : ∀ X, j.g G X = j.db X) :
    j.sharp j.kappa - j.sharp j.zeta = -j.proj G := by
  refine h.ext fun Z => ?_
  rw [map_sub,sub_apply,h.sharp_pair,h.sharp_pair,map_neg,neg_apply,h.proj_symm,hG,Jet.zeta_apply]
  ring

end Rows

open AngularGeometry (Jet)
open Coarea (NullSetting sliceGradient)
open Coarea.NullSetting (Plane)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M}

section Phase

variable {J : Time.Domain} {t u : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)

/-- The vector that represents a covector in the metric. On covectors that vanish on `T` this is the
raising of the slice, see `slice_sharp`. -/
abbrev raise (p : M) (a : TangentSpace I p →L[ℝ] ℝ) : TangentSpace I p := (jet h p).sharp a

/-- The frame derivatives at a point. Spatial vectors are those with `dt(X) = 0`, screen vectors
satisfy in addition `du(Z) = 0`. -/
structure FrameRules (p : M) : Prop where
  /-- `D_TT = v_Σ`. -/
  time_time : h.der h.T p (h.T p) = lapseGradient h p
  /-- `D_XT = -k(X,·)^♯`. -/
  spatial_time : ∀ X : TangentSpace I p, mvfderiv I t p X = 0 →
    h.der h.T p X = -raise h p ((jet h p).k X)
  /-- `D_XY = ∇_XY - k(X,Y)T`. -/
  spatial_field : ∀ Y : ∀ q : M, TangentSpace I q, SmoothField I Y →
    (∀ q, mvfderiv I t q (Y q) = 0) → ∀ X : TangentSpace I p, mvfderiv I t p X = 0 →
      h.der Y p X = nabla h Y p X - (jet h p).k X (Y p) • h.T p
  /-- `∇_XN = ΘX + g(X,N)α`. -/
  spatial_normal : ∀ X : TangentSpace I p, mvfderiv I t p X = 0 →
    nabla h h.N p X = raise h p ((jet h p).theta X) + g p X (h.N p) • alpha h p
  /-- `D_ZL = χZ - κ(Z)L`. -/
  screen_generator : ∀ Z : TangentSpace I p, mvfderiv I t p Z = 0 → mvfderiv I u p Z = 0 →
    h.der h.L p Z = raise h p ((jet h p).chi Z) - (jet h p).kappa Z • h.L p
  /-- `D_LL = -dL`. -/
  generator_generator : h.der h.L p (h.L p) = -(jet h p).d • h.L p
  /-- `D_NL = -ζ^♯ - δL`. -/
  normal_generator : h.der h.L p (h.N p) =
    -raise h p (jet h p).zeta - (jet h p).delta • h.L p
  /-- `D_LN = U - dT`. -/
  generator_normal : h.der h.N p (h.L p) = raise h p (jet h p).U - (jet h p).d • h.T p
  /-- `α = κ - ζ^♯`. -/
  alpha_torsion : alpha h p = raise h p (jet h p).kappa - raise h p (jet h p).zeta
  /-- `α = -∇_P log b`. -/
  alpha_gradient : alpha h p = -(jet h p).proj (gradient I g (fun q => Real.log (h.b q)) p)
  /-- `L log b = -d`. -/
  generator_log : mvfderiv I (fun q => Real.log (h.b q)) p (h.L p) = -(jet h p).d

variable (ho : h.Optical) (p : M)
include ho

/-- `α = κ - ζ^♯`. -/
theorem alpha_vectors : alpha h p = raise h p (jet h p).kappa - raise h p (jet h p).zeta :=
  (alpha_eq h p ho).trans (row_alpha (jet_laws h ho p))

/-- Lemma `st:A-exact:frame`. All frame derivatives at every point of the closed slab. -/
theorem frame_rules : FrameRules h p := by
  have hl := jet_laws h ho p
  have hs {X : TangentSpace I p} (hX : mvfderiv I t p X = 0) : (jet h p).g X (jet h p).T = 0 :=
    (hl.symm _ _).trans ((h.T_perp_iff p X).mpr hX)
  refine ⟨?_,fun X _ => row_time hl X,fun Y hY hYt X _ => ?_,fun X hX => ?_,fun Z hZ hZu => ?_,
    hl.generator.1,?_,?_,alpha_vectors h ho p,?_,hl.generator.2⟩
  · refine hl.ext fun Z => ?_
    refine (hl.acceleration Z).trans ?_
    change _ = g p (gradient I g (fun q => Real.log (h.n q)) p +
      mvfderiv I (fun q => Real.log (h.n q)) p (h.T p) • h.T p) (Z : TangentSpace I p)
    rw [map_add,add_apply,map_smul,smul_apply,h.metric.toSmoothMetric.gradient_pairing]
    rfl
  · have hd := h.metric.toSmoothMetric.pair_deriv hY h.smooth_T p X
    have h₀ : (fun q => g q (Y q) (h.T q)) = fun _ => (0:ℝ) := funext fun q =>
      (h.metric.symm q _ _).trans ((h.T_perp_iff q _).mpr (hYt q))
    rw [h₀,mvfderiv_const,zero_apply,h.metric.symm p (Y p)] at hd
    change (0:ℝ) = g p (h.der Y p X) (h.T p) + g p (h.der h.T p X) (Y p) at hd
    have he : g p (h.der Y p X) (h.T p) = (jet h p).k X (Y p) := by
      rw [Jet.k_apply]
      exact eq_neg_of_add_eq_zero_left hd.symm
    rw [nabla,he,add_sub_cancel_right]
  · have hX' : X = (h.screen p).proj X + g p X (h.N p) • h.N p := by
      have h₁ := Jet.Laws.split (j := jet h p) X
      rw [hs hX,zero_smul,sub_zero] at h₁
      rw [projection_eq]
      exact h₁
    have hp : nabla h h.N p ((h.screen p).proj X) = raise h p ((jet h p).theta X) := by
      rw [nabla,derivative_normal,projection_eq]
      exact row_normal hl X
    have ha (W : TangentSpace I p) (c : ℝ) : nabla h h.N p (W + c • h.N p) =
        nabla h h.N p W + c • alpha h p := by
      simp only [alpha,nabla,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
      module
    exact (congrArg (nabla h h.N p) hX').trans ((ha _ _).trans (by rw [hp]))
  · have hp : (jet h p).proj Z = Z := Jet.Laws.proj_eq (hs hZ) (by
      refine (hl.symm _ _).trans ((h.N_pair hZ).trans ?_)
      rw [hZu,mul_zero])
    have h₁ := hl.horizontal Z
    rw [hp] at h₁
    exact h₁
  · refine hl.along_N.trans ?_
    rw [neg_smul,sub_eq_add_neg,add_comm,← sub_eq_add_neg]
    rfl
  · rw [derivative_normal]
    exact hl.normal_along
  · rw [alpha_vectors h ho]
    exact row_log hl fun X => h.metric.toSmoothMetric.gradient_pairing _ _ _

omit ho

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

/-- A smooth section of `ker dt` restricts to a smooth field on each slice, and `∇` in the frame
derivatives is the Levi-Civita connection of the induced metric applied to this field. -/
theorem slice_rules {Y : ∀ q : M, TangentSpace I q} (hY : SmoothField I Y)
    (hYt : ∀ q, mvfderiv I t q (Y q) = 0) (r : J) :
    ∃ Z : ∀ x : P r, TangentSpace S x, ContMDiff S (𝓘(ℝ,V)).tangent ∞ (T% Z) ∧
      (∀ x, mfderiv S I (j r) x (Z x) = Y (j r x)) ∧
      ∀ (x : P r) (v : TangentSpace S x), mfderiv S I (j r) x
        ((h.toTemporalSlab.slice_metric r).toSmoothMetric.vectorDerivative Z x v) =
          nabla h Y (j r x) (mfderiv S I (j r) x v) := by
  have hZ := projected_field (h.toTemporalSlab.slice_metric r).toSmoothMetric
    h.metric.toSmoothMetric (h.smooth r) hY
  have he (x : P r) : mfderiv S I (j r) x (InducedConnection.projection
      (h.toTemporalSlab.slice_metric r).toSmoothMetric x (Y (j r x))) = Y (j r x) := by
    rw [slice_projection h,h.metric.symm,(h.T_perp_iff _ _).mpr (hYt _),zero_smul,add_zero]
  exact ⟨_,hZ,he,fun x v => nabla_slice h ((hZ x).mdifferentiableAt (by simp))
    (field_differentiable hY _) (Eventually.of_forall fun y => (he y).symm) v⟩

/-- On every section `P_{r,z}` the vector `α` is minus the gradient of the restriction of
`log b`. -/
theorem section_rules (ho : h.Optical) (r : J) (z : ℝ) (x : h.sectionDomain r z) :
    letI := (h.embedded r z).charted
    alpha h (h.sectionInclusion r z x) = -mfderiv 𝓘(ℝ,Plane) I (h.sectionInclusion r z) x
      (gradient 𝓘(ℝ,Plane) (inducedField 𝓘(ℝ,Plane) I (h.sectionInclusion r z) g)
        ((fun q => Real.log (h.b q)) ∘ h.sectionInclusion r z) x) := by
  letI := (h.embedded r z).charted
  rw [section_gradient h ((h.smooth_b.log h.b_pos).mdifferentiable _)]
  exact (frame_rules h ho _).alpha_gradient

end Phase

/-- The identities hold at each angle of an optical family. -/
theorem Family.frame_rules {T₀ : ℝ} {hT : 0 < T₀} {t : M → ℝ}
    {P : Time.Domain.closedInterval hT → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {𝔲 : M × Angular.Sphere → ℝ}
    (F : Family (V := V) I g hT t P j 𝔲) (θ : Angular.Sphere) (p : M) :
    FrameRules (F.phase θ) p :=
  HessianProjection.frame_rules (F.phase θ) (F.phase_optical θ) p

end Curvature.Optical.HessianProjection
