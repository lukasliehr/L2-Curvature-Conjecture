import Curvature.Dispersive.Phase.Chart
import Curvature.Dispersive.Rays.Definition
import Curvature.Measure.Coarea.FoliationChart.Linear
import Curvature.Measure.Coarea.SpacetimeChart.Relative

/-!
# Local extensions of the rays

For Lemma `st:dispersive:ray-lemma`. In a chart at a point of the slab the clock and the three
optical coordinates have open smooth extensions, and by (D5) their joint differential is
invertible. The inverse function along the line of fixed optical coordinates extends the ray. It
stays in the slab at the times of `J`, also at a cap, since there the region of the chart is given
by the clock.
-/

open Set Module Manifold
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Dispersive.Rays

open Angular (Sphere Space planeAt)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}

local notation "S" => 𝓘(ℝ,V)
local notation "R³" => EuclideanSpace ℝ (Fin 3)

section Labels

variable (h : PhaseFamily (V := V) I g J t P j o u) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))

/-- The clock and the three optical coordinates at a fixed direction. -/
def labels (p : M) : ℝ × R³ :=
  (t p,(EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => h.coordinate θ e i p)

/-- The clock and the optical coordinates have an open smooth extension in every chart. -/
theorem labels_extension {b p : M} (hb : p ∈ (extChartAt I b).source) :
    ∃ (F : E → ℝ × R³) (O : Set E), IsOpen O ∧ extChartAt I b p ∈ O ∧ ContDiffOn ℝ ∞ F O ∧
      (∀ q ∈ (extChartAt I b).source, extChartAt I b q ∈ O →
        F (extChartAt I b q) = labels h θ e q) ∧
      ∀ v : TangentSpace I p, fderiv ℝ F (extChartAt I b p) (chartD I b p v) =
        (mvfderiv I t p v,(EuclideanSpace.equiv (Fin 3) ℝ).symm fun i =>
          mvfderiv I (h.coordinate θ e i) p v) := by
  obtain ⟨f,D,Hf⟩ := h.smooth_clock p b hb
  choose k D' Hk using fun i => h.smooth_coordinate θ e i p b hb
  let A := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine ⟨fun y => (f y,A fun i => k i y),D ∩ ⋂ i, D' i,
    Hf.isOpen.inter (isOpen_iInter_of_finite fun i => (Hk i).isOpen),
    ⟨Hf.mem,mem_iInter.mpr fun i => (Hk i).mem⟩,?_,fun q hq hO => ?_,fun v => ?_⟩
  · exact (Hf.smooth.mono inter_subset_left).prodMk (A.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => (Hk i).smooth.mono
        (inter_subset_right.trans (iInter_subset _ i))))
  · exact Prod.ext (Hf.agrees q hq hO.1) (congrArg A (funext fun i =>
      (Hk i).agrees q hq (mem_iInter.mp hO.2 i)))
  · have h₁ := ((Hf.smooth.contDiffAt (Hf.isOpen.mem_nhds Hf.mem)).differentiableAt
      (by simp)).hasFDerivAt
    have h₂ (i) := (((Hk i).smooth.contDiffAt ((Hk i).isOpen.mem_nhds
      (Hk i).mem)).differentiableAt (by simp)).hasFDerivAt
    have h₃ := h₁.prodMk (A.toContinuousLinearMap.hasFDerivAt.comp _ (hasFDerivAt_pi.mpr h₂))
    refine (DFunLike.congr_fun h₃.fderiv _).trans (Prod.ext ?_ (congrArg A (funext fun i => ?_)))
    · exact (DFunLike.congr_fun (Hf.deriv hb Hf.mem) v).symm
    · exact (DFunLike.congr_fun ((Hk i).deriv hb (Hk i).mem) v).symm

variable [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

omit [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
/-- The differential of an optical diffeomorphism on a slice is injective. -/
theorem optical_injective {r : J} {F : P r ≃ₘ^∞⟮S,𝓘(ℝ,Target θ)⟯ Target θ} (hF : ⇑F = h.Φ r θ)
    (z : P r) : Function.Injective (h.opticalD r θ e z) := by
  let A : Target θ ≃L[ℝ] R³ := (targetBasis e).repr.toContinuousLinearEquiv
  have h₁ : MDifferentiableAt S 𝓘(ℝ,Target θ) F z := F.contMDiff.mdifferentiable (by simp) z
  have h₂ : h.opticalD r θ e z = A.toContinuousLinearMap.comp (mfderiv S 𝓘(ℝ,Target θ) F z) := by
    have h₃ : (fun y => (targetBasis e).repr (h.Φ r θ y)) = A ∘ F := by rw [hF]; rfl
    rw [PhaseFamily.opticalD,h₃]
    exact (A.hasMFDerivAt.comp z h₁.hasMFDerivAt).mfderiv
  rw [h₂]
  have h₄ := F.mfderivToContinuousLinearEquiv_coe (by simp) (x := z)
  rw [← h₄]
  exact A.injective.comp (F.mfderivToContinuousLinearEquiv (by simp) z).injective

/-- By (D5) the differentials of the clock and the optical coordinates have no common kernel. -/
theorem labels_injective {r : J} (hF : ∃ F : P r ≃ₘ^∞⟮S,𝓘(ℝ,Target θ)⟯ Target θ, ⇑F = h.Φ r θ)
    (z : P r) {v : TangentSpace I (j r z)} (h₀ : mvfderiv I t (j r z) v = 0)
    (h₁ : ∀ i, mvfderiv I (h.coordinate θ e i) (j r z) v = 0) : v = 0 := by
  obtain ⟨F,hF⟩ := hF
  have hv : v ∈ LinearMap.range (mfderiv S I (j r) z).toLinearMap := by
    rw [h.tangent_eq_ker]
    exact h₀
  obtain ⟨w,rfl⟩ := hv
  have hw : w = 0 := by
    refine optical_injective h θ e hF z ?_
    rw [map_zero]
    ext i
    rw [h.opticalD_apply,restrict_deriv h.toTemporalSlab
      ((h.smooth_coordinate θ e i).mdifferentiable (j r z))]
    exact h₁ i
  rw [hw]
  exact map_zero _

end Labels

namespace Interval

variable {h : PhaseFamily (V := V) I g J t P j o u} {K : Set ℝ} (R : Interval h K)
    (a : K) (x : P (R.time a)) (θ : Sphere) (τ : K)

/-- The optical coordinates determine the point of the ray in its slice. -/
theorem labels_γ (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {q : M} {r : K}
    (hq : labels h θ e q = (r.val,(labels h θ e (R.γ a x θ τ)).2)) : q = R.γ a x θ r := by
  have h₀ : q ∈ range (j (R.time r)) := by
    rw [h.levels]
    exact congrArg Prod.fst hq
  obtain ⟨z,rfl⟩ := h₀
  refine congrArg (j (R.time r)) (R.ζ_unique a x θ r ?_)
  rw [← R.Φ_ζ a x θ τ]
  apply (targetBasis e).repr.injective
  ext i
  rw [h.coordinate_eq,h.coordinate_eq]
  exact congrFun ((EuclideanSpace.equiv (Fin 3) ℝ).symm.injective (congrArg Prod.snd hq)) i

variable [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

/-- In every chart at a point of the ray the ambient curve has a smooth extension to an open
interval, also when the time is an included endpoint. Its derivative is `nL` in the chart. -/
theorem extension (b : M) (hb : R.γ a x θ τ ∈ (extChartAt I b).source) :
    ∃ (c : ℝ → E) (U : Set ℝ), IsOpen U ∧ U.OrdConnected ∧ τ.val ∈ U ∧ ContDiffOn ℝ ∞ c U ∧
      HasDerivAt c (chartD I b (R.γ a x θ τ)
        (h.n (R.γ a x θ τ) • h.L (R.γ a x θ τ) θ)) τ.val ∧
      ∀ r : K, r.val ∈ U → R.γ a x θ r ∈ (extChartAt I b).source ∧
        extChartAt I b (R.γ a x θ r) = c r.val := by
  let e : OrthonormalBasis (Fin 2) ℝ (planeAt θ) :=
    (stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))
  let p := R.γ a x θ τ
  let y₀ := extChartAt I b p
  obtain ⟨F,O,hO,hy,hF,hag,hdF⟩ := labels_extension h θ e hb
  have hc : y₀ ∈ (extChartAt I b).target := (extChartAt I b).map_source hb
  let O' := O ∩ I.symm ⁻¹' (chartAt H b).target
  have hO' : IsOpen O' := hO.inter ((chartAt H b).open_target.preimage I.continuous_symm)
  have hy' : y₀ ∈ O' := by
    refine ⟨hy,?_⟩
    rw [extChartAt_target] at hc
    exact hc.1
  have hinj : Function.Injective (fderiv ℝ F y₀) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨v,rfl⟩ := (chartD_invertible I hb).surjective w
    have hw' := (hdF v).symm.trans hw
    have hv : v = 0 := labels_injective h θ e (R.charts (R.time τ) τ.property θ) _
      (congrArg Prod.fst hw') fun i => congrFun ((EuclideanSpace.equiv (Fin 3) ℝ).symm.injective
        ((congrArg Prod.snd hw').trans (map_zero _).symm)) i
    rw [hv,map_zero]
  have hdim : finrank ℝ E = finrank ℝ (ℝ × R³) := by
    rw [h.dimension,finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  have hsurj : Function.Surjective (fderiv ℝ F y₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ F y₀).toLinearMap) hdim).mp hinj
  let split : E ≃L[ℝ] (ℝ × R³) × (Fin 0 → ℝ) := .ofFinrankEq (by
    rw [finrank_prod,← hdim,finrank_fin_fun,add_zero])
  obtain ⟨ψ,h₀,hsub,hs₁,hs₂,hl⟩ := Coarea.local_coordinates split hO' hy'
    (hF.mono inter_subset_left) hsurj
  let L : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ R³).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × R³) (Fin 0 → ℝ)).comp split.toContinuousLinearMap)
  have hL : IsOpenMap L := isOpenMap_fst.comp (isOpenMap_fst.comp split.isOpenMap)
  have htarget (y) (hy : y ∈ ψ.source) (hi : y ∈ range I) : y ∈ (extChartAt I b).target := by
    rw [extChartAt_target]
    exact ⟨(hsub hy).2,hi⟩
  have hvalue (q : M) (hq : q ∈ (extChartAt I b).source) (hs : extChartAt I b q ∈ ψ.source) :
      (split (ψ (extChartAt I b q))).1 = labels h θ e q :=
    (hl _).trans (hag q hq (hsub hs).1)
  have hside (y) (hy : y ∈ ψ.source) (hi : y ∈ range I) :
      L (ψ y) ∈ J.carrier ∧ (L (ψ y) ∈ interior J.carrier ↔ y ∈ interior (range I)) := by
    have hy₁ := htarget y hy hi
    obtain ⟨q,hq,rfl⟩ := (extChartAt I b).surjOn hy₁
    have h₁ : L (ψ (extChartAt I b q)) = t q := congrArg Prod.fst (hvalue q hq hy)
    rw [h₁]
    refine ⟨h.values q,(h.interior q).symm.trans
      ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := I) (by simp : (∞ : ℕ∞ω) ≠ 0)
        (chart_mem_atlas H b) (by rwa [← extChartAt_source I])).trans ?_)⟩
    have h₂ := extChartAt_target_eventuallyEq_of_mem hy₁
    exact ⟨h₂.mem_interior,h₂.symm.mem_interior⟩
  obtain ⟨ρ,hρ,hB⟩ := Metric.isOpen_iff.mp ψ.open_target (ψ y₀) (ψ.map_source h₀)
  have hrel := Coarea.relative_image J L hL I.isClosed_range
    (I.range_subset_closure_interior (extChartAt_target_subset_range b hc)) ψ h₀
    Metric.isOpen_ball (convex_ball (ψ y₀) ρ) (Metric.mem_ball_self hρ) hB hside
  let w₀ : R³ := (labels h θ e p).2
  let m : ℝ → E := fun r => split.symm ((r,w₀),0)
  have hm : ContDiff ℝ ∞ m := split.symm.contDiff.comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  have hm₀ : m τ.val = ψ y₀ := by
    have h₁ : (τ.val,w₀) = labels h θ e p := Prod.ext (R.clock_γ a x θ τ).symm rfl
    exact split.symm_apply_eq.mpr (Prod.ext (h₁.trans (hvalue p hb h₀).symm)
      (Subsingleton.elim _ _))
  have hm₁ (r : ℝ) : (split (m r)).1 = (r,w₀) :=
    congrArg Prod.fst (split.apply_symm_apply ((r,w₀),0))
  obtain ⟨δ,hδ,hU⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hm.continuous) τ.val
    (show m τ.val ∈ Metric.ball (ψ y₀) ρ from hm₀ ▸ Metric.mem_ball_self hρ)
  have hsm : ContDiffOn ℝ ∞ (ψ.symm ∘ m) (Metric.ball τ.val δ) :=
    hs₂.comp hm.contDiffOn fun r hr => hB (hU hr)
  have hc₀ : (ψ.symm ∘ m) τ.val = y₀ := by
    rw [Function.comp_apply,hm₀,ψ.left_inv h₀]
  refine ⟨ψ.symm ∘ m,Metric.ball τ.val δ,Metric.isOpen_ball,
    (convex_ball τ.val δ).ordConnected,Metric.mem_ball_self hδ,hsm,?_,fun r hr => ?_⟩
  · have hd := ((hsm.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hδ))).differentiableAt (by simp)).hasDerivAt
    have hF' : HasFDerivAt F (fderiv ℝ F y₀) ((ψ.symm ∘ m) τ.val) := by
      rw [hc₀]
      exact ((hF.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have h₁ := hF'.comp_hasDerivAt τ.val hd
    have h₂ : HasDerivAt (F ∘ (ψ.symm ∘ m)) ((1:ℝ),(0:R³)) τ.val := by
      refine ((hasDerivAt_id' τ.val).prodMk (hasDerivAt_const _ w₀)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with r hr
      rw [Function.comp_apply,Function.comp_apply,← hl,ψ.right_inv (hB (hU hr)),hm₁]
    have h₃ : fderiv ℝ F y₀ (chartD I b p (h.n p • h.L p θ)) = ((1:ℝ),(0:R³)) := by
      refine (hdF _).trans (Prod.ext ?_ ?_)
      · change mvfderiv I t p (h.n p • h.L p θ) = 1
        rw [map_smul]
        exact h.L_time p θ
      · refine (EuclideanSpace.equiv (Fin 3) ℝ).injective (funext fun i => ?_)
        change mvfderiv I (h.coordinate θ e i) p (h.n p • h.L p θ) = 0
        have h₄ : mvfderiv I (h.coordinate θ e i) p (h.L p θ) = 0 :=
          Fin.cases (h.L_u p θ) (fun i => h.L_label p (e i)) i
        rw [map_smul,h₄,smul_zero]
    exact hd.congr_deriv (hinj ((h₁.unique h₂).trans h₃.symm))
  · have hr' := hU hr
    let y := ψ.symm (m r.val)
    have hy₁ : y ∈ ψ.source := ψ.map_target (hB hr')
    have hy₂ : y ∈ range I := by
      have h₂ : L (m r.val) = r.val := congrArg Prod.fst (hm₁ r.val)
      have h₁ : m r.val ∈ Metric.ball (ψ y₀) ρ ∩ L ⁻¹' J.carrier :=
        ⟨hr',by rw [mem_preimage,h₂]; exact R.subset r.property⟩
      rw [← hrel] at h₁
      exact h₁.2
    obtain ⟨q,hq,hq'⟩ := (extChartAt I b).surjOn (htarget y hy₁ hy₂)
    have h₂ : labels h θ e q = (r.val,w₀) := by
      rw [← hvalue q hq (by rw [hq']; exact hy₁),hq',ψ.right_inv (hB hr'),hm₁]
    obtain rfl := R.labels_γ a x θ τ e h₂
    exact ⟨hq,hq'⟩

end Interval
end Curvature.Dispersive.Rays
