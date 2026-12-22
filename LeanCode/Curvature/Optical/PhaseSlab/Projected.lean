import Curvature.Optical.AngularGeometry.Derived

/-!
# Projected derivatives and other extensions of a screen tensor

Definition `st:fm136-1:optical-slab`. A covariant screen field on an open part of the slab is
extended by the screen projection in each slot and differentiated with the spacetime connection.
The restriction to screen slots is the projected derivative. The evaluation rule holds at each
point for fields that are smooth near it within the slab, so another smooth extension changes the
derivative only through the normal components of the derivatives of the arguments. The directions
are arbitrary and the points of an included endpoint are allowed.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin slotAction slotAction_apply)
open ClosedData (coords)
open Slab (side coord)
open Function (update)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {χ : OpenPartialHomeomorph M E} {p : ℝ × M} {r : ℕ}
    {W : Set (ℝ × M)}

local notation "𝓢" => 𝓘(ℝ,E)

variable (J) in
/-- Smooth vector fields on the part of the slab in `W`, with limits at included endpoints. -/
def VectorOn (W : Set (ℝ × M)) (Y : ℝ × M → ℝ × E) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓢 ∞ M, ∀ p ∈ W, p.1 ∈ J.carrier → p.2 ∈ χ.source →
    ContDiffWithinAt ℝ ∞ (rep χ Y) (side J.carrier E) (coords χ p)

variable (J) in
/-- Smooth covariant tensor fields on the part of the slab in `W`. -/
def TensorOn (W : Set (ℝ × M)) (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓢 ∞ M, ∀ p ∈ W, p.1 ∈ J.carrier → p.2 ∈ χ.source →
    ContDiffWithinAt ℝ ∞ (repT χ T) (side J.carrier E) (coords χ p)

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem region_nhds (J : Time.Domain) (hx : p.2 ∈ χ.source) :
    region J χ ∈ 𝓝[side J.carrier E] (coords χ p) :=
  inter_mem_nhdsWithin _ ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _,χ.map_source hx⟩)

theorem _root_.Curvature.Optical.AngularGeometry.NormalSlab.SmoothVector.on
    {Y : ℝ × M → ℝ × E} (h : SmoothVector J Y) : VectorOn J W Y := fun χ hχ _ _ hp hx =>
  (h χ hχ _ (mem_region.mpr ⟨hp,χ.map_source hx⟩)).mono_of_mem_nhdsWithin (region_nhds J hx)

theorem _root_.Curvature.Optical.AngularGeometry.NormalSlab.SmoothTensor.on
    {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (h : SmoothTensor J T) : TensorOn J W T :=
  fun χ hχ _ _ hp hx => (h χ hχ _ (mem_region.mpr ⟨hp,χ.map_source hx⟩)).mono_of_mem_nhdsWithin
    (region_nhds J hx)

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem near_open (hW : IsOpen W) (hp : p ∈ W) (hx : p.2 ∈ χ.source) :
    ∀ᶠ z : ℝ × E in 𝓝 (coords χ p), z.2 ∈ χ.target ∧ (z.1,χ.symm z.2) ∈ W := by
  have hc : ContinuousOn (fun z : ℝ × E => (z.1,χ.symm z.2)) (univ ×ˢ χ.target) :=
    continuousOn_fst.prodMk (χ.continuousOn_symm.comp continuousOn_snd fun _ hz => hz.2)
  have ho := hc.isOpen_inter_preimage (isOpen_univ.prod χ.open_target) hW
  have hm : coords χ p ∈ univ ×ˢ χ.target ∩ (fun z : ℝ × E => (z.1,χ.symm z.2)) ⁻¹' W := by
    refine ⟨⟨mem_univ _,χ.map_source hx⟩,?_⟩
    change (p.1,χ.symm (χ p.2)) ∈ W
    rwa [χ.left_inv hx]
  filter_upwards [ho.mem_nhds hm] with z hz using ⟨hz.1.2,hz.2⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M] {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}
    {Y : Fin r → ℝ × M → ℝ × E}

theorem repT_preferred (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) :
    repT (preferred p) T (coords (preferred p) p) = T p := by
  ext m
  have h := repT_apply (preferred_atlas (E := E) p) (preferred_source p) T m
  simpa only [frame_preferred] using h

theorem rep_preferred (Y : ℝ × M → ℝ × E) (p : ℝ × M) :
    rep (preferred p) Y (coords (preferred p) p) = Y p := by
  rw [rep_coords (preferred_source p),frame_preferred]

theorem side_point (J : Time.Domain) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ × E} (hz : z.1 ∈ J.carrier) : UniqueDiffWithinAt ℝ (side J.carrier E) z :=
  side_unique J E z ⟨hz,mem_univ _⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The components of an evaluation are the evaluation of the components. -/
theorem coord_eval (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) {z : ℝ × E} (hz : z.2 ∈ χ.target) :
    coord χ (fun q => T q fun i => Y i q) z = repT χ T z fun i => rep χ (Y i) z := by
  rw [repT,pull_apply]
  refine congrArg (T _) (funext fun i => ?_)
  exact (inverse_frame hχ (p := (z.1,χ.symm z.2)) (χ.map_target hz) _).symm

variable [FiniteDimensional ℝ E] (D : NormalSlab J E M)

/-- The evaluation rule `X(T(Y)) = (D_X T)(Y) + ∑ T(…,D_X Y_i,…)` at one point. -/
theorem eval_rule (hp : p ∈ W) (hJ : p.1 ∈ J.carrier) (hT : TensorOn J W T)
    (hY : ∀ i, VectorOn J W (Y i)) (X : ℝ × E) :
    diff J (fun q => T q fun i => Y i q) p X = D.covT p T X (fun i => Y i p) +
      ∑ i, T p (update (fun i => Y i p) i (D.cov p (Y i) X)) := by
  have hχ := preferred_atlas (E := E) p
  have hx := preferred_source (E := E) p
  have hu : UniqueDiffWithinAt ℝ (side J.carrier E) (coords (preferred p) p) := side_point J E hJ
  have h₁ := ((hT _ hχ p hp hJ hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₂ (i : Fin r) :=
    ((hY i _ hχ p hp hJ hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h := h₁.continuousMultilinearMap_apply h₂
  have he : coord (preferred p) (fun q => T q fun i => Y i q) =ᶠ[𝓝[side J.carrier E]
      coords (preferred p) p] fun z => repT (preferred p) T z fun i => rep (preferred p) (Y i) z :=
    ((near_open isOpen_univ (mem_univ p) hx).filter_mono nhdsWithin_le_nhds).mono fun z hz =>
      coord_eval hχ hz.1
  have hd : diff J (fun q => T q fun i => Y i q) p = _ :=
    (h.congr_of_eventuallyEq he (coord_eval hχ ((preferred p).map_source hx))).fderivWithin hu
  rw [hd]
  simp only [repT_preferred,rep_preferred]
  change _ = D.covTIn (preferred p) (repT (preferred p) T) (coords (preferred p) p) X _ +
    ∑ i, T p (update (fun i => Y i p) i
      (D.covIn (preferred p) (rep (preferred p) (Y i)) (coords (preferred p) p) X))
  simp only [covTIn,covIn,add_apply,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,slotAction_apply,repT_preferred,rep_preferred,
    ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib,
    ContinuousMultilinearMap.apply_apply,sum_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  ring

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem repT_sub (T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) :
    repT χ (fun q => T q - T' q) = fun z => repT χ T z - repT χ T' z := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem TensorOn.sub (h : TensorOn J W T) (h' : TensorOn J W T') :
    TensorOn J W (fun q => T q - T' q) := fun χ hχ p hp hJ hx =>
  (h χ hχ p hp hJ hx).sub (h' χ hχ p hp hJ hx)

theorem covT_sub (hp : p ∈ W) (hJ : p.1 ∈ J.carrier) (hT : TensorOn J W T)
    (hT' : TensorOn J W T') (X : ℝ × E) :
    D.covT p (fun q => T q - T' q) X = D.covT p T X - D.covT p T' X := by
  have hχ := preferred_atlas (E := E) p
  have hx := preferred_source (E := E) p
  have h₁ := (hT _ hχ p hp hJ hx).differentiableWithinAt (by simp)
  have h₂ := (hT' _ hχ p hp hJ hx).differentiableWithinAt (by simp)
  rw [covT,covT,covT,covTIn,covTIn,covTIn,repT_sub,fderivWithin_fun_sub (side_point J E hJ) h₁ h₂]
  simp only [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_sub]
  abel

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
/-- A function that vanishes on the slab near a point has derivative zero there. -/
theorem diff_zero [NormedAddCommGroup F] [NormedSpace ℝ F] (hW : IsOpen W) (hp : p ∈ W)
    (hJ : p.1 ∈ J.carrier) {f : ℝ × M → F} (hf : ∀ q ∈ W, q.1 ∈ J.carrier → f q = 0) :
    (diff J f p : (ℝ × E) →L[ℝ] F) = 0 := by
  have hx := preferred_source (E := E) p
  have he : coord (preferred (E := E) p) f =ᶠ[𝓝[side J.carrier E]
      coords (preferred p) p] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,(near_open hW hp hx).filter_mono nhdsWithin_le_nhds]
      with z hz hw using hf _ hw.2 hz.1
  have h₀ : coord (preferred (E := E) p) f (coords (preferred p) p) = 0 := by
    rw [coord_apply hx]
    exact hf p hp hJ
  change fderivWithin ℝ (coord (preferred p) f) (side J.carrier E) (coords (preferred p) p) = 0
  rw [he.fderivWithin_eq h₀,fderivWithin_fun_const]
  rfl

section Phase

variable {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ : A}
    {F F' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The extension `F̄` of a covariant tensor field by the screen projection in each slot. -/
def bar (θ : A) (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  AngularGeometry.pull (P.proj p θ) (F p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem bar_apply (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) (m : Fin r → ℝ × E) :
    bar P θ F p m = F p fun i => P.proj p θ (m i) := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- On screen vectors the extension has the values of the field. -/
theorem bar_screen (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) {m : Fin r → ℝ × E}
    (hm : ∀ i, P.proj p θ (m i) = m i) : bar P θ F p m = F p m := by
  rw [bar_apply]
  exact congrArg _ (funext hm)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The projected derivative `D^P_X F` is the restriction of `D_X F̄` to the screen slots. -/
theorem DP_screen (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (X : ℝ × E) {m : Fin r → ℝ × E}
    (hm : ∀ i, P.proj p θ (m i) = m i) : P.DP θ F p X m = D.covT p (bar P θ F) X m := by
  rw [PositivePhase.DP,pull_apply]
  exact congrArg _ (funext hm)

variable [IsManifold 𝓘(ℝ,G) ∞ A]

/-- The derivative of the difference `A = F' - F̄` of two smooth extensions of a screen field on
an open set, evaluated on local screen vector fields, in every direction of the slab. -/
theorem extension_formula (hθ : θ ∈ O) (hW : IsOpen W) (hp : p ∈ W) (hJ : p.1 ∈ J.carrier)
    (hF : TensorOn J W (bar P θ F)) (hF' : TensorOn J W F')
    (he : ∀ q ∈ W, q.1 ∈ J.carrier → bar P θ F' q = bar P θ F q)
    (hY : ∀ i, VectorOn J W (Y i))
    (hs : ∀ i, ∀ q ∈ W, q.1 ∈ J.carrier → P.proj q θ (Y i q) = Y i q) (X : ℝ × E) :
    D.covT p (fun q => F' q - bar P θ F q) X (fun i => Y i p) =
      -∑ i, (F' p - bar P θ F p) (update (fun i => Y i p) i
        (D.cov p (Y i) X - P.proj p θ (D.cov p (Y i) X))) := by
  have hz (q : ℝ × M) (hq : q ∈ W) (hJq : q.1 ∈ J.carrier) (m : Fin r → ℝ × E)
      (hm : ∀ i, P.proj q θ (m i) = m i) : (F' q - bar P θ F q) m = 0 := by
    rw [sub_apply,sub_eq_zero,← bar_screen P F' hm,he q hq hJq]
  have h := eval_rule D hp hJ (hF'.sub hF) hY X
  rw [diff_zero hW hp hJ fun q hq hJq => hz q hq hJq _ fun i => hs i q hq hJq] at h
  have hv (i : Fin r) : (F' p - bar P θ F p) (update (fun i => Y i p) i
      (P.proj p θ (D.cov p (Y i) X))) = 0 := hz p hp hJ _ fun j => by
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact (P.laws hJ hθ).proj_proj _
    · simp only [Function.update_of_ne hj,hs j p hp hJ]
  simp only [ContinuousMultilinearMap.map_update_sub,hv,sub_zero]
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Another smooth extension has a derivative that differs from the projected one by the normal
components of the derivatives of the arguments. -/
theorem extension_change (hθ : θ ∈ O) (hW : IsOpen W) (hp : p ∈ W) (hJ : p.1 ∈ J.carrier)
    (hF : TensorOn J W (bar P θ F)) (hF' : TensorOn J W F')
    (he : ∀ q ∈ W, q.1 ∈ J.carrier → bar P θ F' q = bar P θ F q)
    (hY : ∀ i, VectorOn J W (Y i))
    (hs : ∀ i, ∀ q ∈ W, q.1 ∈ J.carrier → P.proj q θ (Y i q) = Y i q) (X : ℝ × E) :
    D.covT p F' X (fun i => Y i p) = P.DP θ F p X (fun i => Y i p) -
      ∑ i, (F' p - bar P θ F p) (update (fun i => Y i p) i
        (D.cov p (Y i) X - P.proj p θ (D.cov p (Y i) X))) := by
  have h := extension_formula P hθ hW hp hJ hF hF' he hY hs X
  rw [covT_sub D hp hJ hF' hF X,sub_apply] at h
  rw [DP_screen P F X fun i => hs i p hp hJ]
  linear_combination h

/-- The projected extension of a smooth tensor field is smooth. -/
theorem TensorOn.bar (hθ : θ ∈ O) (hF : TensorOn J W F) : TensorOn J W (bar P θ F) := by
  intro χ hχ p hp hJ hx
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have ha := PositivePhase.preferred_angle (G := G) hθ
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  have h₁ : ContDiffWithinAt ℝ ∞ (fun z => (P.optics hχ hψ).proj (z,chartAt G θ θ))
      (side J.carrier E) (coords χ p) :=
    (P.at_angle hχ hψ ha (LocalOptics.smooth_proj (P := P.optics hχ hψ)) _
      (mem_region.mpr ⟨hJ,χ.map_source hx⟩)).mono_of_mem_nhdsWithin (region_nhds J hx)
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin r => ℝ × E) (fun _ : Fin r => ℝ × E) ℝ
  have hC := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := fun _ : Fin r => (ℝ × E) →L[ℝ] ℝ × E)
    (F := ((ℝ × E) [×r]→L[ℝ] ℝ) →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ) C
  have h : ContDiff ℝ ∞ (fun B : (ℝ × E) →L[ℝ] ℝ × E => C (fun _ => B)) :=
    hC.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have h₂ := (h.contDiffAt.comp_contDiffWithinAt _ h₁).clm_apply (hF χ hχ p hp hJ hx)
  have he : ∀ z ∈ region J χ, repT χ (PhaseSlab.bar P θ F) z =
      AngularGeometry.pull ((P.optics hχ hψ).proj (z,chartAt G θ θ)) (repT χ F z) := fun z hz => by
    obtain ⟨q,hq,hy,rfl⟩ := region_point hz
    rw [repT_coords hy,repT_coords hy]
    ext m
    simp only [pull_apply,PhaseSlab.bar]
    refine congrArg (F q) (funext fun i => ?_)
    have hr : frame χ q (P.proj q θ ((frame χ q).inverse (m i))) =
        (P.optics hχ hψ).proj (coords χ q,chartAt G θ θ) (frame χ q ((frame χ q).inverse (m i))) :=
      (P.jet_chart hχ hψ hq hy ha).proj _
    rw [frame_inverse hχ hy] at hr
    rw [← hr,inverse_frame hχ hy]
  exact h₂.congr_of_eventuallyEq (Filter.mem_of_superset (region_nhds J hx) he)
    (he _ (mem_region.mpr ⟨hJ,χ.map_source hx⟩))

end Phase

end Curvature.Optical.PhaseSlab
