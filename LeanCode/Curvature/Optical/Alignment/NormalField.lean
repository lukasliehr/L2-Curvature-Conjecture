import Curvature.Optical.Alignment.ComponentBound
import Curvature.Optical.Alignment.FaceDerivative
import Curvature.Optical.Alignment.Observer

/-!
# The covector of the derivative of the normal on a face

For Lemma `st:fd115-3:normal-coefficients`. The covector `W♭` is a smooth screen tensor. On a face
its section derivative is the screen part of `𝐃W`, and its time derivative in the parallel frame is
`Π𝐃_{nL}W`. The observer length of L is `√2`, so both are bounded by the observer length of `𝐃W`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open ClosedData (coords)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (ScreenFrame metric_slice)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Flat
variable {J : Time.Domain} {D : NormalSlab J Space Space} {Y : Event → Event} {p : Event}

/-- The covector field `g(Y,·)` of a smooth vector field is smooth. -/
theorem flat_tensor_smooth (hY : SmoothVector J Y) :
    SmoothTensor J fun q => one (D.metric q (Y q)) := fun χ hχ => by
  have h := (D.chart (Θ := ℝ) hχ isOpen_univ).smooth_g
  change ContDiffOn ℝ ∞ (D.metricIn χ) _ at h
  refine (one.contDiff.comp_contDiffOn (h.clm_apply (hY χ hχ))).congr fun z hz => ?_
  obtain ⟨q,-,hx,rfl⟩ := region_point hz
  rw [repT_coords hx]
  refine ContinuousMultilinearMap.ext fun m => ?_
  rw [pull_apply]
  change D.metric q (Y q) ((frame χ q).inverse (m 0)) =
    D.metricIn χ (coords χ q) (rep χ Y (coords χ q)) (m 0)
  rw [rep_coords hx,← D.metricIn_frame hχ hx,frame_inverse hχ hx]

/-- The covariant derivative of the covector `g(Y,·)` is the covector of the one of Y. -/
theorem flat_tensor_cov (hY : SmoothVector J Y) (hp : p.1 ∈ J.carrier) (X : Event)
    (m : Fin 1 → Event) : D.covT p (fun q => one (D.metric q (Y q))) X m =
      D.metric p (D.cov p Y X) (m 0) := by
  have hZ : SmoothVector J fun _ : Event => m 0 := Buffer.vector_of_contDiff contDiffOn_const
  have h₁ := D.eval_rule (flat_tensor_smooth (D := D) hY) (fun _ : Fin 1 => hZ) hp X
  have h₂ := D.metric_rule hY hZ hp X
  have hm : (fun _ : Fin 1 => m 0) = m := funext fun i => congrArg m (Subsingleton.elim _ _)
  rw [Fin.sum_univ_one,hm] at h₁
  change diff J (fun q => D.metric q (Y q) (m 0)) p X = _ + D.metric p (Y p)
    (Function.update m 0 (D.cov p (fun _ => m 0) X) 0) at h₁
  rw [Function.update_self] at h₁
  linarith

end Flat

variable {Λ S : ℝ}

namespace Background
variable (B : Background Λ S) (σ : Sign) (θ : Sphere) (v : planeAt θ) {p : Event}

/-- The covector field `W♭` of the derivative `W = d_ωN[v]` of the unit normal. -/
def flatW : SlotField 1 := fun p => one (B.datum.slab.metric p
  ((B.datum.phase σ).W p θ ((identifyPlane θ).symm v)))

theorem flatW_tensor : (B.datum.phase σ).ScreenTensor θ (B.flatW σ θ v) where
  smooth := flat_tensor_smooth (B.slab_W_smooth σ θ v)
  screen p hp := ContinuousMultilinearMap.ext fun m => by
    have hl := (B.datum.phase σ).laws (p := p) hp (mem_univ θ)
    rw [pull_apply]
    refine (hl.proj_symm _ (m 0)).symm.trans ?_
    exact congrArg (fun X => B.datum.slab.metric p X (m 0))
      (PositivePhase.W_screen (P := B.datum.phase σ) hp (mem_univ θ) _)

section Point
variable (hp : p.1 ∈ Icc 0 S)
include hp

theorem DP_flatW (X : Event) (m : Fin 1 → Event) :
    (B.datum.phase σ).DP θ (B.flatW σ θ v) p X m =
      B.gradientW σ θ v p ![X,(B.datum.phase σ).proj p θ (m 0)] := by
  rw [PositivePhase.DP,pull_apply,B.datum.slab.covT_congr (B.flatW_tensor σ θ v).screen hp]
  exact flat_tensor_cov (B.slab_W_smooth σ θ v) hp X _

/-- The section derivative of `W♭` is the screen part of `𝐃W`. -/
theorem nabla_flatW : (B.datum.phase σ).nabla θ (B.flatW σ θ v) p =
    Optical.AngularGeometry.pull ((B.datum.phase σ).proj p θ) (B.gradientW σ θ v p) :=
  ContinuousMultilinearMap.ext fun m => by
    rw [PositivePhase.nabla_apply,B.DP_flatW σ θ v hp]
    rfl

variable {e : Fin 2 → ℝ × Space} (he : ScreenFrame (B.datum.phase σ) p θ e)
include he

theorem flatW_size : frameLength e (B.flatW σ θ v p) =
    B.datum.slab.length p (B.W σ θ v p) := by
  have hl := (B.datum.phase σ).laws (p := p) hp (mem_univ θ)
  have hs : (B.datum.phase σ).ScreenPair p θ e :=
    ⟨fun i => ⟨(hl.symm _ _).trans (he.mem i).1,(hl.symm _ _).trans (he.mem i).2⟩,he.ortho⟩
  have hW : (B.datum.phase σ).W p θ ((identifyPlane θ).symm v) ∈ (B.datum.phase σ).plane p θ :=
    ((B.datum.phase σ).plane_proj hp (mem_univ θ)).mpr
      (PositivePhase.W_screen (P := B.datum.phase σ) hp (mem_univ θ) _)
  have h := PositivePhase.size_flat hp (mem_univ θ) hW hs
  rw [hs.size hp (mem_univ θ)] at h
  refine h.trans (congrArg Real.sqrt ?_)
  rw [B.W_slab σ θ v hp]
  refine (metric_slice _ _ _).trans ?_
  change _ * 0 * 0 + _ = _
  rw [mul_zero,zero_add]
  rfl

/-- The projected derivative along L costs the observer length `√2` of L. -/
theorem DP_flatW_le : frameLength e ((B.datum.phase σ).DP θ (B.flatW σ θ v) p
    ((B.datum.phase σ).L p θ)) ≤ √2 * B.lengthW σ θ v p := by
  obtain ⟨b,h0,h1,h2,h3,hb⟩ := he.extend (B.datum.phase σ) hp (mem_univ θ)
  let x (i j : Fin 4) : ℝ := B.gradientW σ θ v p ![b i,b j]
  have hs : B.lengthW σ θ v p ^ 2 = ∑ i, ∑ j, x i j ^ 2 := by
    refine (PhaseSlab.size_sq B.datum.slab hp hb (B.gradientW σ θ v p)).trans ?_
    rw [← Fintype.sum_prod_type']
    refine Eq.trans (Finset.sum_congr rfl fun I _ => ?_)
      ((finTwoArrowEquiv (Fin 4)).sum_comp fun y => x y.1 y.2 ^ 2)
    rw [Real.norm_eq_abs,sq_abs]
    refine congrArg (· ^ 2) (congrArg (B.gradientW σ θ v p) (funext fun i => ?_))
    fin_cases i <;> rfl
  have hv (a : Fin 2) : (B.datum.phase σ).DP θ (B.flatW σ θ v) p ((B.datum.phase σ).L p θ)
      (fun _ => e a) = B.gradientW σ θ v p ![b 0,e a] + B.gradientW σ θ v p ![b 1,e a] := by
    rw [B.DP_flatW σ θ v hp,PhaseSlab.proj_of_mem _ (he.mem a),h0,h1]
    change B.datum.slab.metric p (B.datum.slab.cov p _ (B.datum.slab.T p +
      (B.datum.phase σ).N p θ)) (e a) = _
    rw [map_add,map_add,add_apply]
    rfl
  have h₀ : 0 ≤ B.lengthW σ θ v p := PhaseSlab.size_nonneg _ _
  refine (sq_le_sq₀ (frameLength_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) h₀)).mp ?_
  rw [mul_pow,Real.sq_sqrt zero_le_two,hs,frameLength_sq]
  have hf : ∑ I : Fin 1 → Fin 2, (B.datum.phase σ).DP θ (B.flatW σ θ v) p
      ((B.datum.phase σ).L p θ) (e ∘ I) ^ 2 = (x 0 2 + x 1 2) ^ 2 + (x 0 3 + x 1 3) ^ 2 := by
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,Fin.sum_univ_two]
    refine congrArg₂ (fun y z : ℝ => y ^ 2 + z ^ 2) ((hv 0).trans ?_) ((hv 1).trans ?_)
    · rw [← h2]
    · rw [← h3]
  rw [hf]
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (x 0 2 - x 1 2),sq_nonneg (x 0 3 - x 1 3),sq_nonneg (x 0 0),
    sq_nonneg (x 0 1),sq_nonneg (x 1 0),sq_nonneg (x 1 1),sq_nonneg (x 2 0),sq_nonneg (x 2 1),
    sq_nonneg (x 2 2),sq_nonneg (x 2 3),sq_nonneg (x 3 0),sq_nonneg (x 3 1),sq_nonneg (x 3 2),
    sq_nonneg (x 3 3)]

end Point

/-! ### On a face -/

variable {C : FaceChart B.datum σ θ} {c K : ℝ} (Q : FaceSetting C c K) {z : ℝ × R₂}

theorem flatW_smooth : Sharp.Frame.Smooth S (C.planeField c (B.flatW σ θ v)) :=
  FaceSetting.planeField_smooth C c (FaceSetting.tensor_smooth (B.flatW_tensor σ θ v))

variable (hz : z.1 ∈ Icc 0 S)
include hz

theorem W_magnitude : Q.A.magnitude (C.planeField c (B.flatW σ θ v)) z =
    B.datum.slab.length (C.face c z) (B.W σ θ v (C.face c z)) :=
  (Q.magnitude_frame _ z).trans (B.flatW_size σ θ v hz (Q.screen_frame hz))

/-- The section derivative of `W♭` on the leaf of time t is bounded by `|𝐃W|`. -/
theorem gradientW_magnitude : Q.A.magnitude (fun z => Sharp.Frame.spatialGradient (Q.A.P z.1)
    (fun y => C.planeField c (B.flatW σ θ v) (z.1,y)) z.2) z ≤ B.lengthW σ θ v (C.face c z) := by
  have h : Q.A.magnitude (fun z => Sharp.Frame.spatialGradient (Q.A.P z.1)
      (fun y => C.planeField c (B.flatW σ θ v) (z.1,y)) z.2) z =
        Q.A.magnitude (C.planeField c ((B.datum.phase σ).nabla θ (B.flatW σ θ v))) z :=
    congrArg (fun G => ‖Sharp.Frame.components (Q.A.e z.1 z.2) 0 2 G‖)
      (Q.gradient_planeField (B.flatW_tensor σ θ v) hz z.2)
  have hp : (C.face c z).1 ∈ Icc 0 S := hz
  rw [h,Q.magnitude_frame,B.nabla_flatW σ θ v hp]
  have hs : Optical.AngularGeometry.pull ((B.datum.phase σ).proj (C.face c z) θ)
      (Optical.AngularGeometry.pull ((B.datum.phase σ).proj (C.face c z) θ)
        (B.gradientW σ θ v (C.face c z))) =
      Optical.AngularGeometry.pull ((B.datum.phase σ).proj (C.face c z) θ)
        (B.gradientW σ θ v (C.face c z)) := ContinuousMultilinearMap.ext fun m => by
    rw [pull_apply,pull_apply,pull_apply]
    exact congrArg _ (funext fun i =>
      ((B.datum.phase σ).laws (p := C.face c z) hp (mem_univ θ)).proj_proj (m i))
  rw [← Dispersive.Rays.size_screen (Q.screen_frame hz) hp (mem_univ θ) hs]
  exact B.screen_gradient_le σ θ v hp

/-- The time derivative of `W♭` in the parallel frame is bounded by `√2|𝐃W|`. -/
theorem timeW_magnitude : Q.A.magnitude (Q.A.Dt (C.planeField c (B.flatW σ θ v))) z ≤
    √2 * B.lengthW σ θ v (C.face c z) := by
  have hp : (C.face c z).1 ∈ Icc 0 S := hz
  have h : Q.A.magnitude (Q.A.Dt (C.planeField c (B.flatW σ θ v))) z =
      Q.A.magnitude (C.planeField c (fun p => B.datum.slab.n p •
        (B.datum.phase σ).DP θ (B.flatW σ θ v) p ((B.datum.phase σ).L p θ))) z :=
    congrArg (fun G => ‖Sharp.Frame.components (Q.A.e z.1 z.2) 0 1 G‖)
      (Q.Dt_planeField (B.flatW_tensor σ θ v) ⟨hz,mem_univ _⟩)
  have hn : B.n (C.face c z) ∈ Icc (1/2:ℝ) 1 := B.lapse _ ⟨hp,mem_univ _⟩
  have hn₁ : |B.datum.slab.n (C.face c z)| ≤ 1 := by
    change |B.n (C.face c z)| ≤ 1
    rw [abs_of_nonneg (by linarith [hn.1])]
    exact hn.2
  rw [h,Q.magnitude_frame,frameLength_smul]
  exact (mul_le_mul hn₁ (B.DP_flatW_le σ θ v hp (Q.screen_frame hz)) (frameLength_nonneg _ _)
    zero_le_one).trans_eq (one_mul _)

end Background
end Curvature.Optical.Alignment
